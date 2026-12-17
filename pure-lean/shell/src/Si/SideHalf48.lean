import SideHalf42

namespace Thomson.Frame33.Parity.SideHalf
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def lateKey (s : D) : Fin 192 := ⟨(poseId s).val, by omega⟩
def side48 (x : V19) : ℝ := 4059/10000 - 2/3 * Literal.SideCopy.lin price x
theorem lateCost : ∀ s : D, lo (lateKey s) = 42 ∧
    index (lateKey s) = (⟨(poseId s).val, by omega⟩ : Fin 8) ∧
    (cost (lateKey s)) * 100000 ≤ 40589 * PoseData.grid := by decide +kernel

theorem cap48 {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (hl : 21/50 ≤ r) (s : D) :
    Literal.SideCopy.lin price (sign change s x) ≤ 4059/10000 := by
  obtain ⟨ha,hb,hq⟩ := lateCost s
  have he : Literal.lowerEdge (lateKey s) ≤ r := by
    rw [Literal.lowerEdge,ha]
    exact le_trans (by norm_num) hl
  have hm := hc.late _ he
  rw [hb] at hm
  change Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) ≤
    Literal.threshold (lateKey s) at hm
  have hu : Literal.threshold (lateKey s) ≤ 40589/100000 := by
    have hz : (cost (lateKey s) : ℝ) * 100000 ≤ 40589 * (PoseData.grid:ℝ) := by exact_mod_cast hq
    apply (div_le_div_iff₀ (by norm_num [PoseData.grid] : 0 < (PoseData.grid:ℝ)) (by norm_num : (0:ℝ) < 100000)).mpr
    exact hz
  linarith only [hm,hu,error hx s]

theorem nonnegative48 {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (hl : 21/50 ≤ r)
    (hr : r ≤ 12/25) (s : D) :
    0 ≤ side48 (sign change s (fun j => r/(8/25)*x j)) := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hl
  have hscale : Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin price (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [side48,sub_nonneg,hscale]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cap48 hx hc hl s)
    (by positivity)) (by norm_num)).trans ?_
  linarith only [hr]
end
end Thomson.Frame33.Parity.SideHalf
#print axioms Thomson.Frame33.Parity.SideHalf.nonnegative48
