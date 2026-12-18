"""Incremental root shell build. Check same-run deltas and authenticated cross-commit inputs."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time
import root_seed as seed

HERE = Path(__file__).resolve().parent
SHELL = HERE / 'shell'
LIMIT, SECONDS = 25, 240
TRUST = {'Classical.choice', 'propext', 'Quot.sound'}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, digest):
    require(path.is_file() and not path.is_symlink(), path)
    data = path.read_bytes()
    require(sha(data) == digest, path)
    return data


def audit(name, text, targets=()):
    require(not re.search(r"sorryAx|declaration uses 'sorry'|ofReduce|error:|error\(lean\.", text), name)
    for report in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text):
        require(set(re.split(r',\s*', report.strip())) <= TRUST, (name, report))
    for t in targets:
        p = re.escape("'" + t + "' depends on axioms:") + r'\s*\[([^\]]*)\]'
        matches = re.findall(p, text)
        require(len(matches) == 1 and set(re.split(r',\s*', matches[0].strip())) <= TRUST,
                ('missing or unexpected axiom report', t, matches))


def github_output(**kvs):
    for k, v in kvs.items():
        print(f'{k}={v}', flush=True)
        if 'GITHUB_OUTPUT' in os.environ:
            with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
                print(f'{k}={v}', file=f)


def unpack_hints(shell, plan, needed, dest):
    import lzma
    dest.mkdir(parents=True, exist_ok=True)
    left = set(needed)
    for piece, spec in plan['packs'].items():
        keep = set(spec['ids']) & left
        if not keep:
            continue
        require(re.fullmatch(r'hints-[0-9]+\.xz', piece), piece)
        data = checked(shell / piece, spec['sha'])
        with lzma.open(io.BytesIO(data)) as f:
            for n in spec['ids']:
                size, digest = plan['hints'][str(n)]
                b = f.read(size)
                require(len(b) == size and sha(b) == digest, n)
                if n in keep:
                    require(type(n) is int and n >= 0, n)
                    (dest / f'{n}.bin').write_bytes(b)
                    left.remove(n)
            require(not f.read(1), piece)
    require(not left, ('missing hints', sorted(left)[:5]))


def numeral_ids(data):
    return sorted(set(map(int, re.findall(
        rb'(?:prismNat|laneScratch|laneBytes)%\s*([0-9]+)', data))))


def materialize_invoice(spec, path):
    # Use the same three projections as Pair cap. totals verifies every
    # generated integer against the digest recorded for this S2 invoice.
    import rebuild
    def column(name):
        return (path / name).read_bytes()
    for name, data in rebuild.pair.totals(spec, column):
        (path / name).write_bytes(data)


def store(out, archive, build, lane, names):
    """Only outputs from completed, checked invocations can enter a checkpoint."""
    hashes = {}
    require(names and len(names) == len(set(names)), 'empty/duplicated batch')
    with tarfile.open(archive, 'x:gz', compresslevel=1) as tar:
        for n in names:
            p = out / (n + '.olean')
            require(p.is_file() and not p.is_symlink() and p.stat().st_size > 0, p)
            hashes[n] = sha(p.read_bytes())
            tar.add(p, arcname=p.name, recursive=False)
        rec = json.dumps({'build': build, 'lane': lane, 'hashes': hashes}).encode()
        member = tarfile.TarInfo('receipt.json')
        member.size = len(rec)
        tar.addfile(member, io.BytesIO(rec))


def restore(folder, out, build, modules, lanes, *, require_closed=True):
    """Never extract archive paths. Constrain names, check build and hash, reject gaps."""
    accepted = set()
    for archive in sorted(folder.glob('root-*.tgz')):
        with tarfile.open(archive, 'r:gz') as tar:
            entries = tar.getmembers()
            require(entries and all(e.isfile() for e in entries) and
                    entries[-1].name == 'receipt.json', archive)
            record = json.load(tar.extractfile(entries[-1]))
            require(record['build'] == build and record['lane'] in lanes, archive)
            hashes = record['hashes']
            require([e.name for e in entries[:-1]] == [n+'.olean' for n in hashes], archive)
            for e in entries[:-1]:
                n = e.name[:-6]
                require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', n) and
                        modules[n]['lane'] == record['lane'] and n not in accepted, n)
                data = tar.extractfile(e).read()
                require(data and sha(data) == hashes[n], n)
                with (out / e.name).open('xb') as f:
                    f.write(data)
                accepted.add(n)
        # The upstream artifacts remain stored in Actions. Reclaim only the runner's download.
        if os.environ.get('GITHUB_ACTIONS') == 'true' and folder == Path(os.environ['RUNNER_TEMP']) / 'parts':
            archive.unlink()
    if not require_closed:
        return accepted
    for n in accepted:
        require(all(d not in modules or d in accepted for d in modules[n]['imports']),
                ('incomplete dependency closure', n))
    return accepted


def context():
    data = (SHELL / 'plan.json').read_bytes()
    plan = json.loads(data)
    build = [os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_SHA'], sha(data)]
    lane = os.environ['ROOT_LANE']
    require(lane in {v['lane'] for v in plan['modules'].values()}, lane)
    return Path(os.environ['RUNNER_TEMP']) / 'root-check', plan, lane, build


def prepare(work, plan, lane, build):
    import ci_cache as cache
    import rebuild as r
    from graphlib import TopologicalSorter
    m = plan['modules']
    upstream = r.table()
    require(not (m.keys() & upstream.keys()), 'upstream module name collision')
    lanes = set(v['lane'] for v in m.values()) if lane == 'end' else {'base', lane}
    names = [n for n in m if m[n]['lane'] == lane]
    checked_libs = work.parent / 'verified'
    fingerprints = cache.fingerprints(upstream)
    keys_root = seed.module_keys(plan, r.PLAN['lean_base'],
                                 {n:k for group in fingerprints.values() for n,k in group.items()})
    for s, keys in fingerprints.items():
        if s not in ('pair', 'graphs') and lane != 'end':
            continue
        hits = cache.eligible(checked_libs / s, keys, upstream)
        require(hits.keys() == keys.keys(), ('upstream', s, len(hits), len(keys)))
    out = work / 'out'
    out.mkdir(parents=True)
    src = work / 'src'
    src.mkdir()
    require(re.fullmatch(seed.LANE, lane), lane)
    required = {n for n in m if m[n]['lane'] in lanes - {lane}}
    prior = set()
    for upstream_lane in sorted(lanes - {lane}):
        need = {n for n in required if m[n]['lane']==upstream_lane}
        file = work.parent / 'imports' / ('checked-shell-'+upstream_lane+'.tgz')
        got = seed.extract(file,build,upstream_lane,need,out,keys_root)
        require(got==need,('prior stage incomplete',upstream_lane,sorted(need-got)[:5]))
        prior.update(got)
        file.unlink()  # disposable download in RUNNER_TEMP
    resumed = restore(work.parent/'parts',out,build,m,{lane},require_closed=False)
    prior.update(resumed)
    seeded = set()
    if seed.PIN.exists() and set(names)-prior:
        from root_downloads import recover_lane
        # A matching producer job supplies the entire lane or fails closed.
        # The end job can use only the successful predecessor and same-run deltas.
        missing = set(names)-prior
        seeded = recover_lane(lane, build, missing, out, keys_root)
        if not seeded:
            seeded = seed.restore_pinned(json.loads(seed.PIN.read_bytes()), missing,
                                         out, keys_root, cache.sha)
        prior.update(seeded)
    for n in prior:
        require(all(d not in m or d in prior for d in m[n]['imports']),('missing dependency',n))
    deps = {n: [d for d in m[n]['imports'] if d in m] for n in names}
    ordered = list(TopologicalSorter(deps).static_order())
    left = [n for n in ordered if n in deps and n not in prior]
    for n in names:
        require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', n) and not (r.BASE/'src'/(n+'.lean')).exists(), n)
        require(set(deps[n]) <= prior | deps.keys(), ('bad partition', n))
    needed, d4 = set(), set()
    for n in names:
        pack = m[n].get('pack')
        require(pack is None or (type(pack) is int and 32 <= pack <= 44 and m[n].get('graph')), n)
        source = (HERE/f'graphs{pack}' if pack is not None else
                  HERE/'s2' if m[n].get('s2') else
                  HERE/'graphs30' if m[n].get('graph') else SHELL/'src'/n[:2])
        data = checked(source/(n+'.lean'), m[n]['sha'])
        require(r.imports(data.decode()) == m[n]['imports'], ('import list', n))
        ids = m[n]['literals']
        require(numeral_ids(data) == ids, ('literal list', n))
        if 'invoice' in m[n]:
            spec = m[n]['invoice']
            first, count = spec['first'], spec['count']
            require(m[n].get('s2') and ids == list(range(first, first+count+3))
                    and [plan['hints'][str(k)] for k in ids[-3:]]
                        == [[None,h] for h in spec['sums']], ('invoice', n))
        if n in prior:
            continue
        (src / (n + '.lean')).write_bytes(data)
        if m[n].get('s2'):
            d4.update(ids[:-3] if 'invoice' in m[n] else ids)
        else:
            needed.update(ids)
    if d4:
        unpack_hints(SHELL, plan, d4, src / 'pair_model/hints')
    unpack_hints(SHELL, plan, needed, src / 'build/prism_hints')
    lean = Path(subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                cwd=r.BASE, text=True).strip()) / 'bin/lean'
    ver = subprocess.check_output([lean, '--version'], text=True)
    require('version 4.29.1' in ver, ver)
    search = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],
                                     cwd=r.BASE, text=True).strip()
    paths = [out, checked_libs/'pair/out', checked_libs/'graphs/out']
    if lane == 'end':
        shadow = work/'shadow'
        r.copy_imports(shadow/'CapCeil', r.BASE/'.lake/build/lib/lean/CapCeil')
        for f in (checked_libs/'radius/out/CapCeil').glob('*.olean'):
            q = shadow/'CapCeil'/f.name
            if q.is_symlink():
                q.unlink()
            q.symlink_to(f)
        paths.extend([shadow] + [checked_libs/s/'out' for s in ('join','radius')])
    paths.extend((r.BASE/x).resolve() for x in search.split(os.pathsep) if x)
    (work/'keys.json').write_text(json.dumps({n:keys_root[n] for n in names}))
    status = {'seeded':len(seeded), 'resumed':len(resumed),'fresh':len(left),'lean': str(lean), 'search': os.pathsep.join(map(str, paths)),
              'left': left, 'total': len(names), 'seq': 0, 'build': build}
    (work/'status.json').write_text(json.dumps(status))
    print(f'{lane} restored {len(names)-len(left)}/{len(names)}, imported {len(required)}', flush=True)
    if not left:
        done()


def done():
    if 'GITHUB_ENV' in os.environ:
        with open(os.environ['GITHUB_ENV'], 'a') as f:
            print('ROOT_DONE=yes', file=f)


def batch(work, plan, lane, build):
    status = json.loads((work/'status.json').read_bytes())
    require(status['build'] == build, 'changed build')
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=status['search'])
    start = time.monotonic()
    passed = []
    limit, seconds = (5, 60) if lane == 'end' else (LIMIT, SECONDS)
    for n in status['left'][:limit]:
        meta = plan.get('modules', {}).get(n, {})
        solo = meta.get('graph') or meta.get('solo')
        # Start a new checkpoint before a long proof or a change of batch policy.
        if passed and (solo or meta.get('s2') != plan.get('modules', {}).get(passed[0], {}).get('s2')):
            break
        if solo or lane == 'end':
            pos = status['total'] - len(status['left']) + len(passed) + 1
            print(f"Starting {lane} {pos}/{status['total']} {n}", flush=True)
        if 'invoice' in meta:
            columns = work / 'src' / 'pair_model/hints'
            env['PAIR_INVOICE_TMP'] = str(columns.resolve())
            materialize_invoice(meta['invoice'], columns)
        target = work / 'out' / (n + '.olean')
        res = subprocess.run([status['lean'],'-j1','--tstack=131072','-o',target,n+'.lean'],
                             cwd=work/'src', env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if res.returncode:
            print(n, res.stdout[:1600], res.stdout[-3400:], flush=True)
            res.check_returncode()
        audit(n, res.stdout, seed.targets_for(plan, n))
        passed.append(n)
        if lane == 'end' and sys.platform == 'linux':
            import resource
            peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            print(f"Checked {n}, batch peak child RSS {peak // 1024} MiB", flush=True)
        # Time limits are checked between complete Lean modules.
        if meta.get('s2'):
            seconds = min(seconds, 60)
        if solo or (meta.get('s2') and len(passed) >= 8) or time.monotonic() - start >= seconds:
            break
    if not passed:
        done()
        return
    seq = status['seq'] + 1
    label = f"root-{lane}-{os.environ['GITHUB_RUN_ATTEMPT']}-{seq:04d}"
    store(work/'out', work/(label+'.tgz'), build, lane, passed)
    status['left'] = status['left'][len(passed):]
    status['seq'] = seq
    (work/'status.json').write_text(json.dumps(status))
    print(f"{lane} {status['total']-len(status['left'])}/{status['total']}, "
          f"{passed[-1]} ({time.monotonic()-start:.1f}s)", flush=True)
    github_output(label=label)
    if not status['left']:
        done()


def finish(work, plan, lane, build):
    status = json.loads((work/'status.json').read_bytes())
    require(status['build'] == build and not status['left'], 'retry this lane from uploaded checkpoints')
    if lane == 'end':
        auditfile = work/'src'/'CheckShell.lean'
        auditfile.write_text('import '+plan['entry']+'\n'+''.join(
            '#print axioms '+t+'\n' for t in plan['targets']) + '#check ' + plan['targets'][-1] + '\n')
        result = subprocess.run([status['lean'],'-j1','--tstack=131072',auditfile.name],
            cwd=work/'src', env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=status['search']),
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout)
        result.check_returncode()
        audit('CheckShell', result.stdout, plan['targets'])
    export_lane(work,build,lane)
    summary=(f"{lane}: {status['total']} verified, {status['seeded']} from prior commit, "
             f"{status['resumed']} resumed, {status['fresh']} compiled.")
    print(summary,flush=True)
    if 'GITHUB_STEP_SUMMARY' in os.environ:
        with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as f:
            print(summary,file=f)


def export_lane(work, build, lane):
    import ci_cache
    keys = json.loads((work/'keys.json').read_bytes())
    out = work/'out'
    index = {}
    for n,key in keys.items():
        path = out/(n+'.olean')
        require(path.is_file() and not path.is_symlink() and path.stat().st_size>0,n)
        index[n] = [key,ci_cache.sha(path)]
    record = json.dumps(dict(index=index,build=build,lane=lane)).encode()
    with tarfile.open(work/('checked-shell-'+lane+'.tgz'),'x:gz',compresslevel=1) as tar:
        header = tarfile.TarInfo('index.json')
        header.size = len(record)
        tar.addfile(header,io.BytesIO(record))
        for n in keys:
            tar.add(out/(n+'.olean'),arcname=n+'.olean',recursive=False)


if __name__ == '__main__':
    {'prepare':prepare,'batch':batch,'finish':finish}[sys.argv[1]](*context())
