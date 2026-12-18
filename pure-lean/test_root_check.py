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
    def test_invoice_inputs(self):
        self.assertEqual(root.numeral_ids(
            b'laneScratch% 12 laneBytes% 71 prismNat% 2 laneBytes% 71'), [2,12,71])
        p = demo()
        p['modules']['B']['invoice'] = {'sums':['a','b','c']}
        old = keys(p)
        p['modules']['B']['invoice']['sums'][0] = 'changed'
        self.assertEqual({k for k in old if keys(p)[k]!=old[k]}, {'B','Result'})
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path/'3.bin').write_bytes(b'column')
            def fake(spec, read):
                self.assertEqual(read('3.bin'), b'column')
                yield '4.bin', b'sum'
            with patch('rebuild.pair.totals', fake):
                root.materialize_invoice({}, path)
            self.assertEqual((path/'4.bin').read_bytes(), b'sum')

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

    def test_extend_entry(self):
        initial = demo()
        p = copy.deepcopy(initial)
        p['modules']['Result']['targets'] = initial['targets']
        p['entry'] = 'Joint30'
        p['targets'] = initial['targets'] + ['new.theorem']
        p['modules']['Joint30'] = dict(sha='x', imports=['Result'], literals=[], lane='end')
        self.assertLessEqual(keys(initial).items(), keys(p).items())
        p['modules']['Result']['targets'] = []
        self.assertNotEqual(keys(initial)['Result'], keys(p)['Result'])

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

    def test_artifacts_beyond_page_four(self):
        import root_downloads as dl
        old = ['lean-pair', 'lean-graphs', 'lean-radius', 'combo',
               'checked-shell-base-1', 'checked-shell-lane01-1']
        names = ['root-lane01-1-%04d' % i for i in range(460)] + old
        rows = [dict(name=n, id=i, expired=False, workflow_run=dict(id=22,
                head_sha='sha', head_repository_id=1, repository_id=1)) for i,n in enumerate(names)]
        def page(path):
            offset = (int(path.split('=')[-1])-1)*100
            return {'artifacts':rows[offset:offset+100]}
        lanes = {'base','lane01','end'}
        with patch.object(seed, 'api', page):
            all_rows = dl.available('22', 'sha')
            self.assertEqual(len(all_rows), 466)
            with self.assertRaises(ValueError):
                dl.select(all_rows[:400], 'end', lanes, 1)
            final = dl.select(all_rows, 'end', lanes, 1)
            self.assertEqual(len(final), 6)
            self.assertEqual(final['inputs/join.tar.zst']['name'], 'combo')
            self.assertEqual(len(dl.select(all_rows,'lane01',lanes,2)),463)
            rows[-1]['workflow_run']['head_sha']='other'
            with self.assertRaisesRegex(ValueError,'origin'):
                dl.available('22','sha')

    def test_select_latest_and_reject_duplicate(self):
        import root_downloads as dl
        rows=[dict(name=n) for n in ('lean-pair','checked-shell-base-2',
              'checked-shell-base-1','root-lane09-1-0001','root-lane09-2-0002','lean-graphs')]
        args = ['lane09',{'lane09','base','end'},2]
        selected=dl.select(rows,*args)
        self.assertEqual(selected['imports/checked-shell-base.tgz'], rows[1])
        self.assertEqual(len(selected),4)
        with self.assertRaisesRegex(ValueError, 'missing inputs'):
            dl.select(rows[:-1],*args)
        with self.assertRaisesRegex(ValueError,'duplicate'):
            dl.select(rows+[rows[0]],*args)

    def test_no_failed_or_unrelated_job_recovery(self):
        import root_downloads as dl
        old=dl.OLD
        current=['1','sha',dl.CONSUMER]
        self.assertEqual(dl.recover_lane('end',old,{'X'},None,{}),set())
        self.assertEqual(dl.recover_lane('base',['1','sha','other'],{'X'},None,{}),set())
        run=dict(id=int(old[0]),head_sha=old[1],head_branch=seed.BRANCH,path=seed.FLOW,
                 event='push',repository=dict(full_name=seed.REPO,id=1),head_repository=dict(id=1))
        job=dict(id=91,name='Root shell base',run_id=run['id'],head_sha=old[1],
                 run_attempt=1,status='completed',conclusion='failure')
        with tempfile.TemporaryDirectory() as tmp:
            pin=Path(tmp)/'partial.json'
            pin.write_text(json.dumps({'build':old,'jobs':{'base':{'job':91}}}))
            with patch.object(dl,'RECOVERY',pin), patch.dict(dl.os.environ,GITHUB_REPOSITORY=seed.REPO):
                with patch.object(seed,'api',side_effect=AssertionError):
                    self.assertEqual(dl.recover_lane('lane06',current,{'X'},None,{}),set())
                    self.assertEqual(dl.recover_lane('base',old,{'X'},None,{}),set())
                for j in [job,dict(job,conclusion='success',name='Root shell lane01')]:
                    with patch.object(seed,'api',side_effect=[run,j]):
                        with self.assertRaisesRegex(ValueError,'producer job'):
                            dl.recover_lane('base',current,{'X'},None,{})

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
                status['seq'] = 1
                graph = {'entry':'other', 'modules':{'T0':{'graph':True}}}
                (d/'status.json').write_text(json.dumps(status))
                root.batch(d,graph,'base',['id'])
                self.assertEqual(json.loads((d/'status.json').read_bytes())['left'],status['left'][1:])
                (d/'status.json').write_text(json.dumps(status))
                root.batch(d,{'entry':'other'},'end',['id'])
                self.assertEqual(json.loads((d/'status.json').read_bytes())['left'],status['left'][5:])
                # S2 saves at most eight modules, and isolates heavy proofs.
                s2 = {'entry':'other', 'modules': {x:{'s2': True} for x in status['left']}}
                for seq, (heavy,count) in enumerate([(None,8),('T2',2),('T0',1)], start=3):
                    status['seq'] = seq
                    if heavy:
                        s2['modules'][heavy]['solo'] = True
                    (d/'status.json').write_text(json.dumps(status))
                    root.batch(d,s2,'base',['id'])
                    self.assertEqual(json.loads((d/'status.json').read_bytes())['left'],status['left'][count:])
                status['seq'] = 2
                status['left'] = ['T25','T26']
                (d/'status.json').write_text(json.dumps(status))
                with patch.object(root,'SECONDS',0):
                    root.batch(d,{'entry':'other'},'base',['id'])
                self.assertEqual(json.loads((d/'status.json').read_bytes())['left'],['T26'])
                with self.assertRaises(ValueError):
                    root.finish(d,{},'base',['id'])


if __name__=='__main__':
    unittest.main()
