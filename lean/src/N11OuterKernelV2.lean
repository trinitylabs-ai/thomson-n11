import N11OuterJets

/-!
# N=11 root, outer cube (radius 47/20000): kernel computations — third-derivative variation, slices 5..9

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem ovar_ok_5 : checkVar N cong (sliceOf N 5 terms jetsOuterLit) (nth [] varOuterLits 5) = true := by
  decide +kernel

theorem ovar_ok_6 : checkVar N cong (sliceOf N 6 terms jetsOuterLit) (nth [] varOuterLits 6) = true := by
  decide +kernel

theorem ovar_ok_7 : checkVar N cong (sliceOf N 7 terms jetsOuterLit) (nth [] varOuterLits 7) = true := by
  decide +kernel

theorem ovar_ok_8 : checkVar N cong (sliceOf N 8 terms jetsOuterLit) (nth [] varOuterLits 8) = true := by
  decide +kernel

theorem ovar_ok_9 : checkVar N cong (sliceOf N 9 terms jetsOuterLit) (nth [] varOuterLits 9) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.ovar_ok_5
#print axioms N11Root.ovar_ok_6
#print axioms N11Root.ovar_ok_7
#print axioms N11Root.ovar_ok_8
#print axioms N11Root.ovar_ok_9
