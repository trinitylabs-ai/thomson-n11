"""Exercise invalidation without needing a Lean build or trusting a test binary."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from argparse import Namespace
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import patch

import ci_cache as c


class Incremental(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m = c.r.table()
        cls.keys = c.fingerprints(cls.m)

    def test_transitive(self):
        changed = {**self.m, 'Next': dict(self.m['Next'], sha256='changed')}
        new = c.fingerprints(changed)
        for same in ('radius','pair'):
            self.assertEqual(new[same], self.keys[same])
        for s, expected in [('graphs', {'Next','Hook32','Preflight','Link18'}), ('join',{'Joint'})]:
            self.assertEqual({k for k in new[s] if new[s][k] != self.keys[s][k]}, expected)

    def test_new_root(self):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d/'root').mkdir()
            (d/'root'/'Demo.lean').write_text('import Joint\n')
            (d/'Joint.lean').write_bytes((c.r.HERE/'Joint.lean').read_bytes())
            m = {**self.m,'Demo':dict(imports=['Joint'],family='join',root=True)}
            with patch.object(c.r, 'HERE', d):
                new = c.fingerprints(m)
            self.assertTrue('Demo' in new['join'])
            del new['join']['Demo']
            self.assertEqual(new,self.keys)

    def test_missing_and_damaged(self):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            keys = self.keys['graphs']
            for k in keys:
                p = d/'out'/c.r.path(k,'.olean')
                p.parent.mkdir(exist_ok=True,parents=True)
                p.write_bytes(b'test fixture')
            c.seal(d,keys)
            self.assertEqual(c.eligible(d,keys,self.m).keys(),keys.keys())
            p = d/'out/Next.olean'
            p.write_bytes(b'corrupt')
            for _ in range(2):
                self.assertEqual(keys.keys() - c.eligible(d,keys,self.m).keys(),
                                 {'Next','Hook32','Preflight','Link18'})
                p.unlink(missing_ok=True)


    def test_radius_schedule(self):
        keys = self.keys['radius']
        order = c.radius_order(keys, self.m)
        self.assertEqual(len(order), 824)
        self.assertEqual(order, c.radius_order(dict(reversed(list(keys.items()))), self.m))
        seen = set()
        for k in order:
            self.assertLessEqual(set(self.m[k]['imports']) & keys.keys(), seen)
            seen.add(k)
        action = (c.r.REPO / '.github/actions/lean-stage/action.yml').read_text()
        ends = [int(x.split("'")[1]) for x in action.splitlines() if x.strip().startswith("end: '")]
        self.assertEqual(ends, list(range(50, len(keys), 50)))

    def test_radius_resume(self):
        keys = self.keys['radius']
        order = c.radius_order(keys, self.m)
        rebuilt = set()

        def fake_run(args, modules, reuse):
            for k in modules:
                p = args.work / 'radius' / 'out' / c.r.path(k, '.olean')
                p.parent.mkdir(parents=True, exist_ok=True)
                if k not in reuse:
                    rebuilt.add(k)
                p.write_bytes(reuse[k].read_bytes() if k in reuse else k.encode())

        with TemporaryDirectory() as tmp, patch.object(c, 'CACHE', Path(tmp)/'cache'), \
             patch.object(c.r, 'run', fake_run), redirect_stdout(StringIO()):
            a = Namespace(stage='radius', work=Path(tmp)/'cold', jobs=2, end=50)
            c.checkpoint(a, self.m, keys, {})
            a.end = 100
            c.checkpoint(a, self.m, keys, {})
            self.assertEqual(rebuilt, set(order[:100]))
            rebuilt.clear()
            a.work = Path(tmp)/'resume'
            for a.end in (50,100,150):
                c.checkpoint(a, self.m, keys, {})
            self.assertEqual(rebuilt, set(order[100:150]))
            hits = c.radius_parts(keys, self.m, {}, 150)
            self.assertEqual(hits.keys(), set(order[:150]))
            victim = order[0]
            hits[victim].write_bytes(b'corrupt')
            recovered = c.radius_parts(keys, self.m, {}, 150)
            self.assertNotIn(victim, recovered)
            for k in recovered:
                self.assertLessEqual(set(self.m[k]['imports']) & keys.keys(), recovered.keys())
            rebuilt.clear()
            a.end = 50
            c.checkpoint(a, self.m, keys, {})
            self.assertEqual(rebuilt, set(order[:50]) - recovered.keys())
            self.assertEqual(c.radius_parts(keys, self.m, {}, 150).keys(), set(order[:150]))


if __name__ == '__main__':
    unittest.main()
