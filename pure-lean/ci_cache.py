"""Incremental builds for trusted CI runners. The default rebuild.py stays cold."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
from graphlib import TopologicalSorter

import rebuild as r

STAGES = ('graphs', 'radius', 'pair', 'join')
# Bump if the compilation flags, trust policy or on-disk layout changes.
FORMAT = 'lean-olean-v1'
CACHE = r.REPO / '.lean-cache'


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def sha(path):
    with path.open('rb') as stream:
        h = hashlib.sha256()
        while chunk := stream.read(2**20):
            h.update(chunk)
        return h.hexdigest()


def group(name, entry):
    return 'join' if name in r.FINAL else entry['family']


def fingerprints(modules):
    # The base and Mathlib are pinned in table(), including the Lean toolchain.
    # Pair files are extracted only during a miss. Literal/generator changes
    # conservatively invalidate all pair outputs, but not graphs or radius.
    common = digest([FORMAT, r.PLAN['lean_base']])
    literal = digest([sha(r.PAIR / 'replay.py'), r.PLAN['regenerate'],
                      [p for p in r.PLAN['archives'] if not p['name'].startswith('source-')]])
    keys = {s: {} for s in STAGES}
    for stage in STAGES:
        names = {k for k, v in modules.items() if group(k, v) == stage}
        # The three independent jobs compile against the pinned base. A module
        # shadowed only in another job is a base dependency until the join.
        deps = {k: set(modules[k]['imports']) & names for k in names}
        for k in TopologicalSorter(deps).static_order():
            v = modules[k]
            if stage == 'pair':
                source = [r.PLAN['modules'][k]['source'], literal]
            elif k == 'Joint':
                source = sha(r.HERE / 'Joint.lean')
            elif v.get('root'):
                source = sha(r.HERE / 'root' / r.path(k, '.lean'))
            elif v.get('shared'):
                source = sha(r.BASE / 'src' / r.path(k, '.lean'))
            else:
                source = v['sha256']  # verified with pair.pinned by table()
            edges = []
            for dep in v['imports']:
                if dep in names or (stage == 'join' and dep in modules):
                    edges.append([dep, keys[group(dep, modules[dep])][dep]])
                else:
                    edges.append([dep, common])
            keys[stage][k] = digest([common, stage, k, source, edges])
    return keys


def eligible(folder, keys, modules):
    """Accept only the exact bytes previously produced for this import closure."""
    try:
        meta = json.loads((folder / 'index.json').read_bytes())
    except (OSError, ValueError):
        return {}
    if not isinstance(meta, dict):
        return {}
    hits = {}
    deps = {k: set(modules[k]['imports']) & keys.keys() for k in keys}
    for k in TopologicalSorter(deps).static_order():
        if not deps[k] <= hits.keys():
            continue
        entry = meta.get(k)
        if not isinstance(entry, list) or len(entry) != 2 or entry[0] != keys[k]:
            continue
        p = folder / 'out' / r.path(k, '.olean')
        if p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(folder.resolve()) and sha(p) == entry[1]:
            hits[k] = p
    return hits


def seal(folder, keys):
    records = {}
    for k in sorted(keys):
        p = folder / 'out' / r.path(k, '.olean')
        r.pair.need(p.is_file() and not p.is_symlink() and p.stat().st_size > 0, k)
        records[k] = [keys[k], sha(p)]
    (folder / 'index.json').write_text(json.dumps(records, sort_keys=True)+'\n')


def output(**items):
    for k, v in items.items():
        line = f'{k}={v}'
        print(line, flush=True)
        if 'GITHUB_OUTPUT' in os.environ:
            with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
                print(line, file=f)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('mode', choices=['key','prepare','build'])
    p.add_argument('stage', choices=STAGES)
    p.add_argument('--jobs', type=int, choices=range(1,5), default=1)
    p.add_argument('--work', type=Path)
    a = p.parse_args()
    m = r.table()
    all_keys = fingerprints(m)
    keys = all_keys[a.stage]
    folder = CACHE / a.stage
    if a.mode == 'key':
        output(key=digest(keys))
        return
    hits = eligible(folder, keys, m)
    if a.mode == 'prepare':
        if len(hits) != len(keys) and a.stage != 'join':
            from seed_cache import fetch
            if fetch(a.stage, digest(keys), folder, keys):
                seal(folder, keys)
                hits = eligible(folder, keys, m)
                r.pair.need(hits.keys() == keys.keys(), 'incomplete seed')
        print(f'{a.stage}: {len(hits)}/{len(keys)} reusable modules')
        output(need_lean=str(len(hits) != len(keys) or a.stage == 'join').lower())
        return
    r.pair.need(a.work is not None, 'missing work directory')
    if a.stage == 'join':
        for s in STAGES[:-1]:
            r.pair.need(eligible(a.work / s, all_keys[s], m).keys() == all_keys[s].keys(),
                        'inconsistent input artifact '+s)
    r.run(a, modules=m, reuse=hits)
    fresh = a.work / a.stage
    seal(fresh, keys)
    # Publish only checked outputs. Never merge stale files into a new entry.
    if folder.exists():
        shutil.rmtree(folder)
    folder.mkdir(parents=True)
    shutil.copyfile(fresh / 'index.json', folder / 'index.json')
    for k in keys:
        rel = Path('out') / r.path(k, '.olean')
        dst = folder / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(fresh / rel, dst)
        except OSError:
            shutil.copyfile(fresh / rel, dst)
    output(reused=len(hits), rebuilt=len(keys)-len(hits))


if __name__ == '__main__':
    main()
