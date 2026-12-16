import CapCeil.CapW05Degree
import CapCeil.CapW5Piece0to4
import CapCeil.CapW5Degree4to24
import CapCeil.CapW5Degree24to34
import CapCeil.CapW5Degree34to69
import CapCeil.CapW5Setup
namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem use_list {xs : List (ℕ × BSpec)}
    (h : allBlkKeysOK (supp3 sc nt) W xs = true) (e : xs = blkSpecs) :
    allBlkKeysOK (supp3 sc nt) W blkSpecs = true := by rw [←e]; exact h
theorem all_blks_ok : allBlkKeysOK (supp3 sc nt) W blkSpecs = true :=
  use_list (W05Degree.join (W05Degree.join (allKeysFast_sound part0to4).1 deg4to24) (W05Degree.join deg24to34 deg34to69)) (by rfl)
theorem all_nn_ok : allNNKeysOK (supp3 sc nt) W nnSpecs = true :=
  by decide +kernel
end Thomson.CapW5
