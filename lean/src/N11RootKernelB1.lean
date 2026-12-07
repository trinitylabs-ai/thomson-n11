import N11RootJets

/-!
# N=11 root: kernel computations — broad cube, pair group 1 of 6 (third order)

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness and bridge files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem broad_ok_1 : checkTerms true tableLit (boxOf rBroad)
    (pairIdx1.map pairTerm) jetsBroadLit1 = true := by decide +kernel

end N11Root

#print axioms N11Root.broad_ok_1
