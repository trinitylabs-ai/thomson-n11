import SideHalf48

namespace Thomson.Frame33.Parity.SideHalf
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

/-- For each of the 21 later bands we may invoke any earlier window for the
same witness. The actual index, lower edge and cost are checked below. -/
def selectedKey (k : Fin 21) (s : D) : Fin 192 :=
  let j := ([16,16,32,36,36,44,44,52,56,60,60,60,72,76,80,80,80,92,92,92,104] :
    List Nat).getD k.val 0
  ⟨j % 108 + (poseId s).val, by omega⟩

theorem selectedCost : ∀ k : Fin 21, ∀ s : D,
    lo (selectedKey k s) ≤ 48+k.val ∧
    index (selectedKey k s) = (⟨(poseId s).val, by omega⟩ : Fin 8) ∧
    0 ≤ cost (selectedKey k s) ∧
    (49+(k.val:ℤ)) * (100000 * cost (selectedKey k s) + PoseData.grid) * 40 ≤
      729 * 100000 * PoseData.grid := by decide +kernel

/-- The ceiling is on the scaled displacement; it does not increase at the
outer endpoint. This is the plane implication only, not an energy bound. -/
theorem selectedPlane {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x))
    (k : Fin 21) (hl : (48+(k.val:ℝ))/100 ≤ r) (hu : r ≤ (49+(k.val:ℝ))/100) (s : D) :
    32 * Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) ≤ 729/40 := by
  obtain ⟨ha,hb,hp,hq⟩ := selectedCost k s
  have he : Literal.lowerEdge (selectedKey k s) ≤ r := by
    apply le_trans _ hl
    unfold Literal.lowerEdge
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast ha
  have hm := hc.late _ he
  rw [hb] at hm
  change Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) ≤
    Literal.threshold (selectedKey k s) at hm
  have hcost : (0:ℝ) ≤ cost (selectedKey k s) := by exact_mod_cast hp
  have hden : (0:ℝ) < PoseData.grid := by norm_num [PoseData.grid]
  have hnon : (0:ℝ) ≤ Literal.threshold (selectedKey k s) + 1/100000 :=
    add_nonneg (div_nonneg hcost hden.le) (by norm_num)
  have hpaid : (49+(k.val:ℝ)) * (Literal.threshold (selectedKey k s) + 1/100000) ≤ 729/40 := by
    have hcst : (49+(k.val:ℝ)) * (100000 * (cost (selectedKey k s):ℝ) + (PoseData.grid:ℝ)) * 40 ≤
        729 * 100000 * (PoseData.grid:ℝ) := by exact_mod_cast hq
    unfold Literal.threshold
    field_simp
    linarith only [hcst]
  have ha' : Literal.SideCopy.lin price (sign change s x) ≤
      Literal.threshold (selectedKey k s) + 1/100000 := by
    linarith only [error hx s,hm]
  have hscale : Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin price (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr0 : 0 ≤ r := le_trans (by positivity) hl
  rw [hscale,← mul_assoc]
  exact ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hu] : 32 * (r/(8/25)) ≤ 49+(k.val:ℝ)) hnon)).trans hpaid

end
end Thomson.Frame33.Parity.SideHalf
#print axioms Thomson.Frame33.Parity.SideHalf.selectedCost
#print axioms Thomson.Frame33.Parity.SideHalf.selectedPlane
