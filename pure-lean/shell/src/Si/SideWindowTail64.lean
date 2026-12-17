import SideHalf48

namespace Thomson.Frame33.Parity.SideHalf
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000


def selectedKey64 (k : Fin 4) (s : D) : Fin 192 :=
  let j := ([72,76,80,80] :
    List Nat).getD k.val 0
  ⟨j % 108 + (poseId s).val, by omega⟩

theorem selectedCost64 : ∀ k : Fin 4, ∀ s : D,
    lo (selectedKey64 k s) ≤ 60+k.val ∧
    index (selectedKey64 k s) = (⟨(poseId s).val, by omega⟩ : Fin 8) ∧
    0 ≤ cost (selectedKey64 k s) ∧
    (61+(k.val:ℤ)) * (100000 * cost (selectedKey64 k s) + PoseData.grid) * 8 ≤
      137 * 100000 * PoseData.grid := by decide +kernel


theorem selectedPlane64 {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x))
    (k : Fin 4) (hl : (60+(k.val:ℝ))/100 ≤ r) (hu : r ≤ (61+(k.val:ℝ))/100) (s : D) :
    32 * Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) ≤ 137/8 := by
  obtain ⟨ha,hb,hp,hq⟩ := selectedCost64 k s
  have he : Literal.lowerEdge (selectedKey64 k s) ≤ r := by
    apply le_trans _ hl
    unfold Literal.lowerEdge
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast ha
  have hm := hc.late _ he
  rw [hb] at hm
  change Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) ≤
    Literal.threshold (selectedKey64 k s) at hm
  have hcost : (0:ℝ) ≤ cost (selectedKey64 k s) := by exact_mod_cast hp
  have hden : (0:ℝ) < PoseData.grid := by norm_num [PoseData.grid]
  have hnon : (0:ℝ) ≤ Literal.threshold (selectedKey64 k s) + 1/100000 :=
    add_nonneg (div_nonneg hcost hden.le) (by norm_num)
  have hpaid : (61+(k.val:ℝ)) * (Literal.threshold (selectedKey64 k s) + 1/100000) ≤ 137/8 := by
    have hcst : (61+(k.val:ℝ)) * (100000 * (cost (selectedKey64 k s):ℝ) + (PoseData.grid:ℝ)) * 8 ≤
        137 * 100000 * (PoseData.grid:ℝ) := by exact_mod_cast hq
    unfold Literal.threshold
    field_simp
    linarith only [hcst]
  have ha' : Literal.SideCopy.lin price (sign change s x) ≤
      Literal.threshold (selectedKey64 k s) + 1/100000 := by
    linarith only [error hx s,hm]
  have hscale : Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin price (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr0 : 0 ≤ r := le_trans (by positivity) hl
  rw [hscale,← mul_assoc]
  exact ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hu] : 32 * (r/(8/25)) ≤ 61+(k.val:ℝ)) hnon)).trans hpaid


theorem lateWindow64 {r : ℝ} (hl : 3/5 ≤ r) (hu : r ≤ 16/25) :
    ∃ k : Fin 4, (60 + (k.val:ℝ))/100 ≤ r ∧ r ≤ (61+(k.val:ℝ))/100 := by
  let t := 100*r - 60
  have ht : 0 ≤ t := by unfold t; linarith only [hl]
  let n := ⌊t⌋₊
  have h₀ : (n : ℝ) ≤ t := Nat.floor_le ht
  have h₁ : t < (n : ℝ)+1 := Nat.lt_floor_add_one t
  by_cases hn : n < 4
  · refine ⟨⟨n, hn⟩, ?_, ?_⟩
    · change (60+(n:ℝ))/100 ≤ r
      unfold t at h₀
      linarith only [h₀]
    · change r ≤ (61+(n:ℝ))/100
      unfold t at h₁
      linarith only [h₁]
  · have h₂ : (4:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
    refine ⟨⟨3, by decide⟩, ?_, ?_⟩
    · change (60+((3:ℕ):ℝ))/100 ≤ r
      unfold t at h₀
      norm_num
      linarith only [h₀,h₂]
    · change r ≤ (61+((3:ℕ):ℝ))/100
      norm_num
      linarith only [hu]

def outerPlane64 (H : ℝ) (u : V19) : ℝ :=
  137/(8*H) - 32/H * Literal.SideCopy.lin price u

theorem lateNonnegative64 {x : V19} {r H : ℝ} (hH : 0 < H) (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (hl : 3/5 ≤ r) (hu : r ≤ 16/25) (s : D) :
    0 ≤ outerPlane64 H (sign change s (fun j => r/(8/25)*x j)) := by
  obtain ⟨k,h₁,h₂⟩ := lateWindow64 hl hu
  have h := selectedPlane64 hx hc k h₁ h₂ s
  rw [outerPlane64, sub_nonneg, div_mul_eq_mul_div, show 137/(8*H) = 137/8/H by field_simp]
  exact div_le_div_of_nonneg_right h hH.le
end
end Thomson.Frame33.Parity.SideHalf
#print axioms Thomson.Frame33.Parity.SideHalf.lateWindow64
#print axioms Thomson.Frame33.Parity.SideHalf.lateNonnegative64

#print axioms Thomson.Frame33.Parity.SideHalf.selectedCost64
