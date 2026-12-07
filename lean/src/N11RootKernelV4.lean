import N11RootJets

/-!
# N=11 root: kernel computations — third-derivative variation, slices 15..18

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness and bridge files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

theorem var_ok_15 : checkVar N cong (sliceOf N 15 terms jetsBroadLit) (nth [] varLits 15) = true := by
  decide +kernel

theorem var_ok_16 : checkVar N cong (sliceOf N 16 terms jetsBroadLit) (nth [] varLits 16) = true := by
  decide +kernel

theorem var_ok_17 : checkVar N cong (sliceOf N 17 terms jetsBroadLit) (nth [] varLits 17) = true := by
  decide +kernel

theorem var_ok_18 : checkVar N cong (sliceOf N 18 terms jetsBroadLit) (nth [] varLits 18) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.var_ok_15
#print axioms N11Root.var_ok_16
#print axioms N11Root.var_ok_17
#print axioms N11Root.var_ok_18
