import CapCeil.CapW05Degree
import CapCeil.CapW0Degree0to24
import CapCeil.CapW0Degree24to34
import CapCeil.CapW0Degree34to85
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem use_list {xs : List (ℕ × BSpec)}
    (h : allBlkKeysOK (supp3 sc nt) W xs = true) (e : xs = blkSpecs) :
    allBlkKeysOK (supp3 sc nt) W blkSpecs = true := by rw [←e]; exact h
theorem all_blks_ok : allBlkKeysOK (supp3 sc nt) W blkSpecs = true :=
  use_list (W05Degree.join (W05Degree.join deg0to24 deg24to34) deg34to85) (by rfl)
theorem all_nn_ok : allNNKeysOK (supp3 sc nt) W nnSpecs = true :=
  (allKeysFast_sound (supp := supp3 sc nt) (W := W) (specs := []) (nnSpecs := nnSpecs) (by decide +kernel)).2
end Thomson.CapW0
