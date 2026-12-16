import CapCeil.CapW05Degree
import CapCeil.CapW6Degree0to24
import CapCeil.CapW6Degree24to34
import CapCeil.CapW6Degree34to69
import CapCeil.CapW6Setup
namespace Thomson.CapW6
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem use_list {xs : List (ℕ × BSpec)}
    (h : allBlkKeysOK (supp3 sc nt) W xs = true) (e : xs = blkSpecs) :
    allBlkKeysOK (supp3 sc nt) W blkSpecs = true := by rw [←e]; exact h
theorem all_blks_ok : allBlkKeysOK (supp3 sc nt) W blkSpecs = true :=
  use_list (W05Degree.join (W05Degree.join deg0to24 deg24to34) deg34to69) (by rfl)
theorem all_nn_ok : allNNKeysOK (supp3 sc nt) W nnSpecs = true :=
  by decide +kernel
end Thomson.CapW6
