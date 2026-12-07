import N11OuterJets

/-!
# N=11 root, outer cube (radius 47/20000): kernel computations — center margin and weighted row sums

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

/-- Row margins of `Uᵀ Hess U` at the center are at least `m0Fix`. -/
theorem center_margin_ok :
    checkMargins N cong (hessOf N terms jetsCenterLit) varOuterLits 0 1 m0Fix = true := by
  decide +kernel

/-- The weights are positive and the weighted row sums of the symmetrized
third-derivative variation are at most `Lfix`. -/
theorem weights_ok : checkWeighted N varOuterLits wFix Lfix = true := by decide +kernel

end N11Root

#print axioms N11Root.center_margin_ok
#print axioms N11Root.weights_ok
