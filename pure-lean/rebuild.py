#!/usr/bin/env python3
"""Build the supplemental Lean modules in a clean, external output tree."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
BASE = REPO / 'lean'
PAIR = REPO / 'pair-cap'
sys.path.insert(0, str(PAIR))
import replay as pair

INV = json.loads((HERE/'inventory.json').read_bytes())
PLAN = json.loads(pair.pinned(PAIR/'manifest.json',
                            json.loads((PAIR/'evidence/build.json').read_bytes())['manifest_sha256']))
# These unmodified base modules transitively use the replacement Cap3Geom.
COMMON = ['Cap3Inst', 'Cap3Psd', 'Cap3Bv', 'Cap3Force', 'Cap3Row', 'Cap3ForceNrm']
TRUST = {'propext', 'Classical.choice', 'Quot.sound'}
FINAL = {'Joint', 'RadiusFinal'}
def path(name, ext):
    if not re.fullmatch(r'\w+(?:\.\w+)*', name):
        raise ValueError(name)
    return name.replace('.', '/') + ext

def imports(text):
    text = re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)
    return re.findall(r'^\s*(?:public\s+)?import\s+([.\w]+)', text, re.M)

def table():
    for key,h in PLAN['lean_base'].items():
        pair.pinned(BASE/key,h)
    pair.order(PLAN)
    for n,v in INV.items():
        text = pair.pinned(HERE/'src'/path(n,'.lean'),v['sha256']).decode()
        pair.need(imports(text)==v['imports'],n)
    pair.need(len(INV)==880 and len(PLAN['modules'])==4918, 'unexpected manifest')
    pair.need(not (INV.keys() & PLAN['modules'].keys()), 'duplicate module')
    m = dict(INV)
    for n in ['CapCeil.'+s for s in COMMON]:
        p = BASE/'src'/path(n,'.lean')
        m[n] = {'imports':imports(p.read_text()), 'family':'radius', 'shared':True}
    m['Joint'] = {'imports':imports((HERE/'Joint.lean').read_text()),'family':'join'}
    for k,v in PLAN['modules'].items():
        m[k] = {'imports':v['imports'], 'family':'pair'}
    windows = json.loads((HERE/'windows.json').read_bytes())
    ids = {k for v in windows.values() for k in v.get('source_modules',[])}
    pair.need(len(ids)==812 and ids<=INV.keys(), 'incomplete window sources')
    pair.pinned(BASE/'src/CapCeil/Cap55Win.lean',windows['8']['source'])
    # Optional downstream modules are isolated from the three upstream builds.
    for f in sorted((HERE/'root').glob('*.lean')):
        n=f.stem
        pair.need(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',n) and not f.is_symlink()
                  and n not in m and not (BASE/'src'/f.name).exists(), 'duplicate or invalid root module '+n)
        text=f.read_text()
        for line in re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S).splitlines():
            if re.search(r'\bimport\b',line):
                pair.need(re.fullmatch(r'\s*(?:public\s+)?import\s+[.\w]+\s*',line),
                          'use one import per line in '+n)
        m[n]={'family':'join', 'imports':imports(text), 'root':True}
    return m

def targets_for(name):
    targets = {
        'PairOnly':list(pair.NAMES),
        'Link18':['Thomson.Graph18.twelve_closed','Thomson.Price13.global_of_faces19'],
        'RadiusFinal':['Thomson.CapCeil.physical_rows','Thomson.CapCeil.radius_lt',
                       'Thomson.CapCeil.radius_exists_lt','Thomson.Cap55.w8_row']+
                      [f'Thomson.CapW{i}.w{i}_row' for i in range(8)],
        'Joint':['Thomson.Price13.global_after_caps','Thomson.Graph18.twelve_closed',
                 'Thomson.Radix.PairPaid.pair_cap','Thomson.CapCeil.radius_exists_lt']}
    return targets.get(name,[])

def check_axioms(name,text):
    if "declaration uses 'sorry'" in text or 'sorryAx' in text:
        raise RuntimeError('unproved declaration: '+name)
    for t in targets_for(name):
        matches = re.findall(re.escape("'"+t+"' depends on axioms:")+r'\s*\[([^\]]*)\]',text)
        if len(matches)!=1 or set(re.split(r',\s*', matches[0].strip())) != TRUST:
            raise RuntimeError('unexpected axiom report for '+t+': '+str(matches))

def copy_imports(dst, src):
    # Lean uses the first directory matching a package name. Do not hide the
    # unmodified CapCeil modules when overlaying individual window proofs.
    for p in src.rglob('*.olean'):
        target=dst/p.relative_to(src)
        target.parent.mkdir(exist_ok=True, parents=True)
        if target.exists() or target.is_symlink():
            raise RuntimeError('conflicting module '+str(target))
        target.symlink_to(p)

def run(args, *, modules=None, reuse=None):
    m=table() if modules is None else modules
    reuse={} if reuse is None else reuse
    def group(n):
        return 'join' if n in FINAL else m[n]['family']
    selected={k for k in m if args.stage=='all' or group(k)==args.stage}
    deps={k:set(m[k]['imports']) & selected for k in selected}
    if args.stage=='check':
        for stage in ['graphs','pair','radius','join']:
            print(stage,sum(group(k)==stage for k in m))
        list(TopologicalSorter({k:set(v['imports']) & m.keys() for k,v in m.items()}).static_order())
        pair.unpack(PLAN,sample=True)
        return
    if args.work is None: raise ValueError('supply an empty work directory')
    root=args.work.resolve()
    root.mkdir(parents=True,exist_ok=True)
    work=root/args.stage
    work.mkdir()
    out=work/'out'; out.mkdir()
    pair.need(reuse.keys() <= selected, 'cache contains unexpected modules')
    for k,old in reuse.items():
        dest=out/path(k,'.olean')
        dest.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(old,dest)
    print(f'{args.stage} reused {len(reuse)}/{len(selected)}, rebuilding {len(selected)-len(reuse)}',flush=True)
    if reuse.keys()==selected and args.stage!='join':
        return
    paths=[out]
    lean=Path(subprocess.check_output(['lake','env','lean','--print-prefix'],cwd=BASE,text=True).strip())/'bin/lean'
    version=subprocess.check_output([lean,'--version'],text=True)
    pair.need('version 4.29.1' in version,version)
    print(version,flush=True)
    if args.stage in ('pair','all'):
        pair.unpack(PLAN,work)
    if args.stage=='join':
        for stage in ('graphs','pair','radius'):
            lib=root/stage/'out'
            for k in m:
                if group(k)==stage:
                    pair.need((lib/path(k,'.olean')).is_file(),'missing '+k)
            paths.append(lib)
    if args.stage in ('join','radius','all'):
        shadow=work/'base'
        copy_imports(shadow/'CapCeil',BASE/'.lake/build/lib/lean/CapCeil')
        # Gather generated files and fallback files in one package.
        if args.stage=='join':
            source=root/'radius/out/CapCeil'
            for p in source.glob('*.olean'):
                q=shadow/'CapCeil'/p.name
                if q.is_symlink():q.unlink()
                q.symlink_to(p)
        else:
            for p in (shadow/'CapCeil').glob('*.olean'):
                if 'CapCeil.'+p.stem in selected:
                    p.unlink()
                else:
                    q=out/'CapCeil'/p.name
                    q.parent.mkdir(exist_ok=True)
                    q.symlink_to(p.resolve())
        paths.insert(1,shadow)
    search=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=BASE,text=True).strip()
    paths.extend((BASE/x).resolve() for x in search.split(os.pathsep) if x)
    env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str,paths)))
    env.pop('PAIR_INVOICE_TMP',None)
    logs=work/'logs';logs.mkdir()
    def build(k):
        local=env.copy()
        d=HERE/'src'
        if k=='Joint':d=HERE
        elif m[k].get('root'):d=HERE/'root'
        elif m[k].get('shared'):d=BASE/'src'
        elif group(k)=='pair':d=work
        target=out/path(k,'.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        if target.is_symlink():raise RuntimeError('unsafe output '+k)
        with tempfile.TemporaryDirectory(dir=work) as scratch:
            if k in PLAN['regenerate']:
                def column(n):
                    b=(work/'columns'/n).read_bytes()
                    (Path(scratch)/n).write_bytes(b)
                    return b
                local['PAIR_INVOICE_TMP']=scratch
                for fn,b in pair.totals(PLAN['regenerate'][k],column):
                    (Path(scratch)/fn).write_bytes(b)
            res=subprocess.run([lean,'-j1','--tstack=131072','-o',target,path(k,'.lean')],
                               cwd=d,env=local,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            (logs/(k+'.log')).write_text(res.stdout)
            if res.returncode or k in ('Joint','Link18','RadiusFinal','PairOnly'):
                print(k,res.stdout[-6000:],flush=True)
            res.check_returncode()
            check_axioms(k,res.stdout)
    order=TopologicalSorter({k:v-reuse.keys() for k,v in deps.items() if k not in reuse})
    order.prepare()
    active={};queue=[];done=len(reuse)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while order.is_active():
            queue.extend(sorted(order.get_ready(),reverse=True))
            while queue and len(active)<args.jobs:
                k=queue.pop()
                active[pool.submit(build,k)]=k
            for f in wait(active,return_when=FIRST_COMPLETED)[0]:
                k=active.pop(f);f.result();order.done(k);done+=1
                if done%10==0 or k in FINAL or done==len(selected):
                    print(f'{args.stage} {done}/{len(selected)} {k}',flush=True)
    # Only the new modules go into an artifact.
    for p in (out/'CapCeil').glob('*.olean'):
        if p.is_symlink():p.unlink()
    for k in selected:
        pair.need((out/path(k,'.olean')).is_file(),k)
    if args.stage=='join':
        # Check exported declarations from the actual combination of imports,
        # including on a full cache hit.
        audit=work/'Audit.lean'
        audit.write_text('import Joint\n'+'\n'.join(
            '#print axioms '+t for t in dict.fromkeys(
                t for name in ['PairOnly','Link18','RadiusFinal','Joint'] for t in targets_for(name)))+'\n')
        result=subprocess.run([lean,'-j1',audit.name],cwd=work,env=env,text=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,flush=True)
        result.check_returncode()
        for name in ['PairOnly','Link18','RadiusFinal','Joint']:
            check_axioms(name,result.stdout)
    print('OK',args.stage,len(selected),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('stage',choices=['all','graphs','pair','radius','join','check'])
    a.add_argument('--work',type=Path)
    a.add_argument('--jobs',type=int,default=1,choices=range(1,5))
    run(a.parse_args())
