import N11OuterJets

/-!
# N=11 root, outer cube (radius 47/20000): kernel computations — pair group 1 of 6 (third order)

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem outer_ok_1 : checkTerms true tableLit (boxOf rOuter)
    (pairIdx1.map pairTerm) jetsOuterLit1 = true := by decide +kernel

end N11Root

#print axioms N11Root.outer_ok_1
