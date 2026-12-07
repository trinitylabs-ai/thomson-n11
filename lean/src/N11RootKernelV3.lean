import N11RootJets

/-!
# N=11 root: kernel computations — third-derivative variation, slices 10..14

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness and bridge files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem var_ok_10 : checkVar N cong (sliceOf N 10 terms jetsBroadLit) (nth [] varLits 10) = true := by
  decide +kernel

theorem var_ok_11 : checkVar N cong (sliceOf N 11 terms jetsBroadLit) (nth [] varLits 11) = true := by
  decide +kernel

theorem var_ok_12 : checkVar N cong (sliceOf N 12 terms jetsBroadLit) (nth [] varLits 12) = true := by
  decide +kernel

theorem var_ok_13 : checkVar N cong (sliceOf N 13 terms jetsBroadLit) (nth [] varLits 13) = true := by
  decide +kernel

theorem var_ok_14 : checkVar N cong (sliceOf N 14 terms jetsBroadLit) (nth [] varLits 14) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.var_ok_10
#print axioms N11Root.var_ok_11
#print axioms N11Root.var_ok_12
#print axioms N11Root.var_ok_13
#print axioms N11Root.var_ok_14
