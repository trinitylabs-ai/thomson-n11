"""Fetch the required Lean artifacts, including those beyond the first 400 results."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

import root_seed as seed
from root_seed import require

RECOVERY = Path(__file__).with_name('recovery_s2.json')
OLD = ['50245952405', '90fa1b3b4b6742ce29e45ad1884c50eb9aff3d7a', 'd88f3662b598876ceb093b80f692c9ebb5bfc66f0fa8acae4f6d0d463b655e3b']
# Only this exact plan may use per-job receipts from the partial build.
CONSUMER = 'ed9b33d697b84c9b7f17a2da089fca21fe319330be11cebb6390b93414eadba4'


def available(run, commit):
    # The listing can move while other lanes upload deltas. Deduplicate by ID.
    found = {}
    for page in range(1, 101):
        data = seed.api(f'runs/{run}/artifacts?per_page=100&page={page}')
        rows = data['artifacts']
        for a in rows:
            if a['expired']:
                continue
            origin = a['workflow_run']
            require(origin['id'] == int(run) and origin['head_sha'] == commit and
                    origin['head_repository_id'] == origin['repository_id'], 'artifact origin')
            found[a['id']] = a
        if len(rows) < 100:
            return list(found.values())
    raise ValueError('unexpectedly many artifacts')


def select(rows, lane, lanes, attempt):
    """Return exact filenames for the most recent complete inputs and our own deltas."""
    require(lane in lanes and all(re.fullmatch(seed.LANE, s) for s in lanes), lane)
    inputs = {'lean-pair': 'pair', 'lean-graphs': 'graphs'}
    if lane == 'end':
        inputs.update({'lean-radius': 'radius', 'combo': 'join'})
    need = lanes - {'end'} if lane == 'end' else {'base'} - {lane}
    result, exports = {}, {}
    for a in rows:
        name = a['name']
        if name in inputs:
            path = 'inputs/' + inputs[name] + '.tar.zst'
        elif m := re.fullmatch(r'checked-shell-(' + seed.LANE + r')-([0-9]+)', name):
            key, num = m[1], int(m[2])
            if key not in need or num > attempt or num < exports.get(key, 0):
                continue
            path = 'imports/checked-shell-' + key + '.tgz'
            if num > exports.get(key, 0):
                result.pop(path, None)
            exports[key] = num
        elif m := re.fullmatch('root-' + lane + r'-([0-9]+)-[0-9]{4}', name):
            if int(m[1]) >= attempt:
                continue
            path = 'parts/' + name + '.tgz'
        else:
            continue
        require(path not in result, ('duplicate artifact', path))
        result[path] = a
    missing = {'inputs/' + s + '.tar.zst' for s in inputs.values()} - result.keys()
    require(not missing and exports.keys() == need, ('missing inputs', missing, need-exports.keys()))
    return result


def download(a, target):
    import ci_cache
    ident = int(a['id'])
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        archive = Path(tmp)/'payload.zip'
        with archive.open('xb') as dest:
            subprocess.run(['gh','api',f'repos/{seed.REPO}/actions/artifacts/{ident}/zip'],
                           check=True, stdout=dest)
        require('sha256:'+ci_cache.sha(archive) == a['digest'], ('artifact digest', ident))
        with zipfile.ZipFile(archive) as z:
            require(z.namelist() == [target.name], ('archive contents', ident))
            with z.open(target.name) as src, target.open('xb') as out:
                shutil.copyfileobj(src, out)
    print('Verified download', a['name'], ident, flush=True)


def recover_lane(lane, build, names, out, keys):
    """Import unchanged producer jobs only for the S2 numeral repair."""
    if lane == 'end' or not RECOVERY.is_file() or build[2] != CONSUMER:
        return set()
    require(os.environ['GITHUB_REPOSITORY'] == seed.REPO, 'wrong repository')
    pin = json.loads(RECOVERY.read_bytes())
    require(pin['build'] == OLD, 'unexpected recovery plan')
    if lane not in pin['jobs']:
        return set()
    rec = pin['jobs'][lane]
    run = seed.api('runs/' + OLD[0])
    require(run['id'] == int(OLD[0]) and run['head_sha'] == OLD[1] and
            run['head_branch'] == seed.BRANCH and run['path'] == seed.FLOW and
            run['event'] == 'push' and run['repository']['full_name'] == seed.REPO and
            run['head_repository']['id'] == run['repository']['id'], 'wrong producer run')
    job = seed.api("jobs/" + str(int(rec['job'])))
    require(job['id'] == rec['job'] and job['name'] == 'Root shell ' + lane and
            job['run_attempt'] == 1 and job['run_id'] == run['id'] and
            job['head_sha'] == OLD[1] and job['status'] == 'completed' and
            job['conclusion'] == 'success', 'unverified producer job')
    a = seed.api("artifacts/" + str(int(rec['id'])))
    require(not a['expired'] and a['id'] == rec['id'] and a['digest'] == rec['digest'] and
            a['name'] == 'checked-shell-' + lane + '-1' and
            a['workflow_run']['id'] == run['id'] and a['workflow_run']['head_sha'] == OLD[1] and
            a['workflow_run']['head_repository_id'] == run['repository']['id'] and
            a['workflow_run']['repository_id'] == run['repository']['id'], 'wrong producer artifact')
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        target = Path(tmp)/('checked-shell-' + lane + '.tgz')
        download(a, target)
        hits = seed.extract(target, OLD, lane, names, out, keys)
    require(hits == names, 'incomplete producer coverage')
    print('Recovered', len(hits), 'verified modules from job', rec['job'], flush=True)
    return hits


def collect():
    require(os.environ['GITHUB_REPOSITORY'] == seed.REPO, 'wrong repository')
    plan = json.loads((seed.HERE/'shell/plan.json').read_bytes())
    lanes = {m['lane'] for m in plan['modules'].values()}
    temp = Path(os.environ['RUNNER_TEMP'])
    rows = available(os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_SHA'])
    files = select(rows, os.environ['ROOT_LANE'], lanes, int(os.environ['GITHUB_RUN_ATTEMPT']))
    print('Selected', len(files), 'of', len(rows), 'artifacts', flush=True)
    for path, a in files.items():
        download(a, temp/path)


if __name__ == '__main__':
    collect()
