"""Regression tests of root checkpoint admission. No Lean theorems are assumed."""
import copy
import io
import json
import tarfile
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import root_check as root
import root_seed as seed


def demo():
    return {'entry':'Result','targets':['example.final'],'modules':{
        'A':dict(imports=['Init'],literals=[1],lane='base',sha='A1'),
        'B':dict(imports=['A'],literals=[],lane='lane01',sha='B1'),
        'C':dict(imports=['PairOnly'],literals=[],lane='lane02',sha='C1'),
        'Result':dict(imports=['B','C'],literals=[],lane='end',sha='D1')},
        'hints':{'1':[4,'hint-sha']}}


def keys(plan):
    return seed.module_keys(plan, 'pinned-Lean', {'PairOnly':'upstream-sha'})


class Reuse(unittest.TestCase):
    def test_incremental_keys(self):
        initial=demo()
        old=keys(initial)
        p=copy.deepcopy(initial)
        p['modules']['B']['lane']='lane02'
        p['modules']['Next']=dict(imports=['C'],literals=[],lane='end',sha='new')
        p['modules']['Result']['imports'].append('Next')
        self.assertEqual([k for k in old if keys(p)[k]!=old[k]],['Result'])
        p['hints']['1'][1]='changed'
        self.assertEqual({k for k in old if keys(p)[k]!=old[k]},{'A','B','Result'})
        new=seed.module_keys(initial, 'pinned-Lean', {'PairOnly':'different'})
        self.assertEqual({k for k in old if new[k]!=old[k]},{'C','Result'})
        self.assertTrue(all(old[k]!=seed.module_keys(initial,'other',{})[k] for k in old))

    def test_prior_commit(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            out=d/'out'
            out.mkdir()
            before=['12','a'*40,'b'*64]
            prev=keys(demo())
            (d/'keys.json').write_text(json.dumps(prev))
            for n in prev:
                (out/(n+'.olean')).write_bytes(('original '+n).encode())
            root.export_lane(d,before,'base')
            hold=d/'checked-shell-base.tgz'
            p=demo()
            p['modules']['A']['sha']='replacement'
            dest=d/'after'
            dest.mkdir()
            got=seed.extract(hold,before,'base',set(p['modules']),dest,keys(p))
            self.assertEqual(got,{'C'})
            self.assertEqual((dest/'C.olean').read_bytes(),b'original C')
            self.assertEqual(len(list(dest.iterdir())),1)
            with self.assertRaises(ValueError):
                seed.extract(hold,['13','a'*40,'b'*64],'base',set(prev),dest,prev)

    def test_bad_object(self):
        with tempfile.TemporaryDirectory() as tmp:
            d=Path(tmp)
            a=d/'archive.tgz'
            with tarfile.open(a,'w:gz') as tar:
                m=json.dumps(dict(build=['12'],lane='base',index={'A':['key','wrong']})).encode()
                for name,data in [('index.json',m),('A.olean',b'tampered')]:
                    info=tarfile.TarInfo(name)
                    info.size=len(data)
                    tar.addfile(info,io.BytesIO(data))
            with self.assertRaisesRegex(ValueError,'corrupted object'):
                seed.extract(a,['12'],'base',{'A'},d,{'A':'key'})
            self.assertFalse((d/'A.olean').exists())

    def test_trust(self):
        r={'id':22,'head_sha':'target','path':seed.FLOW,'event':'push',
           'head_branch':seed.BRANCH,'status':'completed','conclusion':'success',
           'repository':{'id':2,'full_name':seed.REPO},'head_repository':{'id':2}}
        seed.check_run(r,22,'target')
        for k,v in [('head_repository',{'id':3}),('head_branch','other'),('event','pull_request'),
                    ('status','queued'),('head_sha','other'),('conclusion','failure'),('path','other')]:
            with self.assertRaises(ValueError):
                seed.check_run({**r,k:v},22,'target')
        with self.assertRaises(ValueError):
            root.audit('unsafe',"'bad' depends on axioms: [sorryAx]", ['bad'])

    def test_limit(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(root.os.environ,{'GITHUB_RUN_ATTEMPT':'1'}):
            d=Path(tmp)
            (d/'src').mkdir()
            (d/'out').mkdir()
            status={'lean':'fixture','search':str(d/'out'),'left':['T'+str(i) for i in range(27)],
                    'seq':0,'build':['id'],'total':27}
            (d/'status.json').write_text(json.dumps(status))
            def one(cmd,**kw):
                Path(cmd[-2]).write_bytes(b'fixture')
                return root.subprocess.CompletedProcess(cmd,0,stdout='')
            with patch.object(root.subprocess,'run',one):
                root.batch(d,{'entry':'other'},'base',['id'])
                self.assertEqual(json.loads((d/'status.json').read_bytes())['left'],['T25','T26'])
                with patch.object(root,'SECONDS',0):
                    root.batch(d,{'entry':'other'},'base',['id'])
                self.assertEqual(json.loads((d/'status.json').read_bytes())['left'],['T26'])
                with self.assertRaises(ValueError):
                    root.finish(d,{},'base',['id'])


if __name__=='__main__':
    unittest.main()
