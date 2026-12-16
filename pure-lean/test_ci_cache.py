"""Exercise invalidation without needing a Lean build or trusting a test binary."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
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


if __name__ == '__main__':
    unittest.main()
