import N11OuterJets

/-!
# N=11 root, outer cube (radius 47/20000): kernel computations — third-derivative variation, slices 10..14

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem ovar_ok_10 : checkVar N cong (sliceOf N 10 terms jetsOuterLit) (nth [] varOuterLits 10) = true := by
  decide +kernel

theorem ovar_ok_11 : checkVar N cong (sliceOf N 11 terms jetsOuterLit) (nth [] varOuterLits 11) = true := by
  decide +kernel

theorem ovar_ok_12 : checkVar N cong (sliceOf N 12 terms jetsOuterLit) (nth [] varOuterLits 12) = true := by
  decide +kernel

theorem ovar_ok_13 : checkVar N cong (sliceOf N 13 terms jetsOuterLit) (nth [] varOuterLits 13) = true := by
  decide +kernel

theorem ovar_ok_14 : checkVar N cong (sliceOf N 14 terms jetsOuterLit) (nth [] varOuterLits 14) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.ovar_ok_10
#print axioms N11Root.ovar_ok_11
#print axioms N11Root.ovar_ok_12
#print axioms N11Root.ovar_ok_13
#print axioms N11Root.ovar_ok_14
