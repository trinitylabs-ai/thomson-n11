import N11OuterJets

/-!
# N=11 root, outer cube (radius 47/20000): kernel computations — third-derivative variation, slices 0..4

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem ovar_ok_0 : checkVar N cong (sliceOf N 0 terms jetsOuterLit) (nth [] varOuterLits 0) = true := by
  decide +kernel

theorem ovar_ok_1 : checkVar N cong (sliceOf N 1 terms jetsOuterLit) (nth [] varOuterLits 1) = true := by
  decide +kernel

theorem ovar_ok_2 : checkVar N cong (sliceOf N 2 terms jetsOuterLit) (nth [] varOuterLits 2) = true := by
  decide +kernel

theorem ovar_ok_3 : checkVar N cong (sliceOf N 3 terms jetsOuterLit) (nth [] varOuterLits 3) = true := by
  decide +kernel

theorem ovar_ok_4 : checkVar N cong (sliceOf N 4 terms jetsOuterLit) (nth [] varOuterLits 4) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.ovar_ok_0
#print axioms N11Root.ovar_ok_1
#print axioms N11Root.ovar_ok_2
#print axioms N11Root.ovar_ok_3
#print axioms N11Root.ovar_ok_4
