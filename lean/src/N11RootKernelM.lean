import N11RootJets

/-!
# N=11 root: kernel computations — diagonal-dominance margins on the broad cube

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness and bridge files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

/-- Row margins of `Uᵀ Hess U` over the cube of radius `19/20000` are at least `mFix`. -/
theorem margins_ok : checkMargins N cong (hessOf N terms jetsCenterLit) varLits rNum rDen mFix
    = true := by decide +kernel

end N11Root

#print axioms N11Root.margins_ok
