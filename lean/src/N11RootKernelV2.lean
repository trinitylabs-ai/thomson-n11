import N11RootJets

/-!
# N=11 root: kernel computations — third-derivative variation, slices 5..9

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness and bridge files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem var_ok_5 : checkVar N cong (sliceOf N 5 terms jetsBroadLit) (nth [] varLits 5) = true := by
  decide +kernel

theorem var_ok_6 : checkVar N cong (sliceOf N 6 terms jetsBroadLit) (nth [] varLits 6) = true := by
  decide +kernel

theorem var_ok_7 : checkVar N cong (sliceOf N 7 terms jetsBroadLit) (nth [] varLits 7) = true := by
  decide +kernel

theorem var_ok_8 : checkVar N cong (sliceOf N 8 terms jetsBroadLit) (nth [] varLits 8) = true := by
  decide +kernel

theorem var_ok_9 : checkVar N cong (sliceOf N 9 terms jetsBroadLit) (nth [] varLits 9) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.var_ok_5
#print axioms N11Root.var_ok_6
#print axioms N11Root.var_ok_7
#print axioms N11Root.var_ok_8
#print axioms N11Root.var_ok_9
