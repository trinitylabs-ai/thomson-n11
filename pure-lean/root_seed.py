"""Reuse immutable module checkpoints from an explicitly pinned Actions run."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
import zipfile
from graphlib import TopologicalSorter
from pathlib import Path

REPO = 'trinitylabs-ai/thomson-n11'
BRANCH = 'codex/pure-lean-20261216'
FLOW = '.github/workflows/pure-lean.yml'
# Change for incompatible Lean options, validation policy or output format.
FORMAT = 'lean-root-v2-linux-x64-j1-tstack131072'
LANE = r'(?:base|end|lane[0-9]{2})'
HERE = Path(__file__).resolve().parent
PIN = HERE / 'root_seed.json'


def require(value, detail):
    if not value:
        raise ValueError(detail)


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                          separators=(',', ':')).encode()).hexdigest()


def targets_for(plan, name):
    # An earlier entry point may become an import of a new one. Keep its
    # original axiom checks as part of the key even when the entry moves.
    if name == plan['entry']:
        return plan['targets']
    return plan.get('modules', {}).get(name, {}).get('targets', [])


def module_keys(plan, base, upstream):
    """Key inputs, never the enclosing commit, pack order, shard or batch ID."""
    m = plan['modules']
    order = TopologicalSorter({k: [d for d in v['imports'] if d in m] for k,v in m.items()})
    keys = {}
    common = digest([FORMAT, base])
    for n in order.static_order():
        v = m[n]
        hints = [[i,plan['hints'][str(i)]] for i in v['literals']]
        edges = [[d, keys[d] if d in m else upstream.get(d,common)] for d in v['imports']]
        checks = targets_for(plan, n)
        fields = [common,n,v['sha'],edges,hints,checks]
        if 'invoice' in v:
            fields.append(v['invoice'])
        keys[n] = digest(fields)
    return keys


def api(path):
    return json.loads(subprocess.check_output(['gh','api',f'repos/{REPO}/actions/{path}']))


def check_run(run, run_id, commit):
    require(run['id'] == run_id and run['head_sha'] == commit and
            run['path'] == FLOW and run['event'] == 'push' and
            run['head_branch'] == BRANCH and run['conclusion'] == 'success' and
            run['status'] == 'completed' and run['repository']['full_name'] == REPO and
            run['head_repository']['id'] == run['repository']['id'], 'untrusted prior run')


def make_pin(run_id, commit):
    """Run on the successful predecessor checkout before preparing its successor."""
    require(re.fullmatch('[a-f0-9]{40}',commit) and
            subprocess.check_output(['git','rev-parse','HEAD'],cwd=HERE,text=True).strip()==commit,
            'check out the intended predecessor first')
    run = api(f'runs/{run_id}')
    check_run(run, run_id, commit)
    raw = subprocess.check_output(['git','show',commit+':pure-lean/shell/plan.json'],cwd=HERE)
    lanes = {n:v['lane'] for n,v in json.loads(raw)['modules'].items()}
    artifacts = {}
    for page in range(1,101):
        rows = api(f'runs/{run_id}/artifacts?per_page=100&page={page}')['artifacts']
        for a in rows:
            match = re.fullmatch(r'checked-shell-('+LANE+r')-([0-9]+)',a['name'])
            if not match or a['expired']:
                continue
            lane, attempt = match[1], int(match[2])
            require(a['workflow_run']['id'] == run_id and a['workflow_run']['head_sha'] == commit
                    and re.fullmatch('sha256:[a-f0-9]{64}', a['digest']), 'invalid artifact')
            if lane not in artifacts or artifacts[lane]['attempt'] < attempt:
                artifacts[lane] = {'id':a['id'],'digest':a['digest'],'attempt':attempt}
        if len(rows)<100:
            break
    require(artifacts.keys()==set(lanes.values()), 'one or more verified lanes missing')
    pin = {'build':[str(run_id), commit, hashlib.sha256(raw).hexdigest()],
           'lanes':lanes, 'artifacts':artifacts}
    PIN.write_text(json.dumps(pin,sort_keys=True,separators=(',',':'))+'\n')
    print('Pinned',len(artifacts),'lanes from run',run_id)


def extract(file, old, expected_lane, wanted, out, keys):
    """Stream only expected ordinary files, never trust archive paths."""
    hits = set()
    with tarfile.open(file, 'r|gz') as tar:
        it = iter(tar)
        first = next(it)
        require(first.isfile() and first.name == 'index.json' and first.size < 16*2**20,'index')
        manifest = json.load(tar.extractfile(first))
        require(manifest['build']==old and manifest['lane']==expected_lane,'origin')
        index = manifest['index']
        seen = set()
        for item in it:
            require(item.isfile() and item.size > 0 and
                    re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*\.olean',item.name), item.name)
            n = item.name[:-6]
            require(n in index and n not in seen,n)
            seen.add(n)
            if n not in wanted or index[n][0]!=keys[n]:
                continue
            data=tar.extractfile(item).read()
            require(hashlib.sha256(data).hexdigest()==index[n][1],('corrupted object',n))
            with (out/item.name).open('xb') as dest:
                dest.write(data)
            hits.add(n)
        require(seen==index.keys(), 'incomplete export')
    return hits


def restore_pinned(pin, names, out, keys, file_sha):
    require(os.environ['GITHUB_REPOSITORY']==REPO, 'wrong repository')
    old = pin['build']
    require(len(old)==3 and old[0].isdigit() and re.fullmatch('[a-f0-9]{40}',old[1]), 'bad pin')
    check_run(api('runs/'+old[0]),int(old[0]),old[1])
    wanted = names & pin['lanes'].keys()
    hits = set()
    for lane in sorted({pin['lanes'][k] for k in wanted}):
        require(re.fullmatch(LANE, lane),lane)
        a = pin['artifacts'][lane]
        ident = int(a['id'])
        meta = api(f'artifacts/{ident}')
        require(meta['name']==f"checked-shell-{lane}-{int(a['attempt'])}" and
                meta['workflow_run']['id']==int(old[0]) and
                meta['workflow_run']['head_sha']==old[1] and
                meta['digest']==a['digest'] and not meta['expired'],'stale pin')
        with tempfile.TemporaryDirectory(dir=out.parent) as folder:
            archive = Path(folder)/'prior.zip'
            with archive.open('wb') as f:
                subprocess.run(['gh','api',f'repos/{REPO}/actions/artifacts/{ident}/zip'],
                               check=True,stdout=f)
            require('sha256:'+file_sha(archive)==a['digest'],'bad artifact hash')
            with zipfile.ZipFile(archive) as z:
                require(z.namelist()==[f'checked-shell-{lane}.tgz'],'unexpected archive name')
                raw=Path(folder)/'previous.tgz'
                with z.open(z.namelist()[0]) as src, raw.open('xb') as dst:
                    shutil.copyfileobj(src,dst)
            nodes = {n for n in wanted if pin['lanes'][n]==lane}
            hits.update(extract(raw,old,lane,nodes,out,keys))
    print(f'Reused {len(hits)} modules from commit {old[1]}',flush=True)
    return hits


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description='Pin the successful previous Root run for reuse')
    p.add_argument('run',type=int)
    p.add_argument('sha')
    args=p.parse_args()
    make_pin(args.run,args.sha)
