import SideHalf48
import SideExtra



namespace Thomson.Frame33.Parity.SideHalf
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000


def selectedKey67 (k : Fin 3) (s : D) : Fin 192 :=
  let j := ([80,92,92] :
    List Nat).getD k.val 0
  ⟨j % 108 + (poseId s).val, by omega⟩

theorem selectedCost67 : ∀ k : Fin 3, ∀ s : D,
    lo (selectedKey67 k s) ≤ 64+k.val ∧
    index (selectedKey67 k s) = (⟨(poseId s).val, by omega⟩ : Fin 8) ∧
    0 ≤ cost (selectedKey67 k s) ∧
    (65+(k.val:ℤ)) * (100000 * cost (selectedKey67 k s) + PoseData.grid) * 256 ≤
      4445 * 100000 * PoseData.grid := by decide +kernel


theorem selectedPlane67 {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x))
    (k : Fin 3) (hl : (64+(k.val:ℝ))/100 ≤ r) (hu : r ≤ (65+(k.val:ℝ))/100) (s : D) :
    32 * Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) ≤ 4445/256 := by
  obtain ⟨ha,hb,hp,hq⟩ := selectedCost67 k s
  have he : Literal.lowerEdge (selectedKey67 k s) ≤ r := by
    apply le_trans _ hl
    unfold Literal.lowerEdge
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast ha
  have hm := hc.late _ he
  rw [hb] at hm
  change Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) ≤
    Literal.threshold (selectedKey67 k s) at hm
  have hcost : (0:ℝ) ≤ cost (selectedKey67 k s) := by exact_mod_cast hp
  have hden : (0:ℝ) < PoseData.grid := by norm_num [PoseData.grid]
  have hnon : (0:ℝ) ≤ Literal.threshold (selectedKey67 k s) + 1/100000 :=
    add_nonneg (div_nonneg hcost hden.le) (by norm_num)
  have hpaid : (65+(k.val:ℝ)) * (Literal.threshold (selectedKey67 k s) + 1/100000) ≤ 4445/256 := by
    have hcst : (65+(k.val:ℝ)) * (100000 * (cost (selectedKey67 k s):ℝ) + (PoseData.grid:ℝ)) * 256 ≤
        4445 * 100000 * (PoseData.grid:ℝ) := by exact_mod_cast hq
    unfold Literal.threshold
    field_simp
    linarith only [hcst]
  have ha' : Literal.SideCopy.lin price (sign change s x) ≤
      Literal.threshold (selectedKey67 k s) + 1/100000 := by
    linarith only [error hx s,hm]
  have hscale : Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin price (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr0 : 0 ≤ r := le_trans (by positivity) hl
  rw [hscale,← mul_assoc]
  exact ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hu] : 32 * (r/(8/25)) ≤ 65+(k.val:ℝ)) hnon)).trans hpaid


theorem lateWindow67 {r : ℝ} (hl : 16/25 ≤ r) (hu : r ≤ 67/100) :
    ∃ k : Fin 3, (64 + (k.val:ℝ))/100 ≤ r ∧ r ≤ (65+(k.val:ℝ))/100 := by
  let t := 100*r - 64
  have ht : 0 ≤ t := by unfold t; linarith only [hl]
  let n := ⌊t⌋₊
  have h₀ : (n : ℝ) ≤ t := Nat.floor_le ht
  have h₁ : t < (n : ℝ)+1 := Nat.lt_floor_add_one t
  by_cases hn : n < 3
  · refine ⟨⟨n, hn⟩, ?_, ?_⟩
    · change (64+(n:ℝ))/100 ≤ r
      unfold t at h₀
      linarith only [h₀]
    · change r ≤ (65+(n:ℝ))/100
      unfold t at h₁
      linarith only [h₁]
  · have h₂ : (3:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
    refine ⟨⟨2, by decide⟩, ?_, ?_⟩
    · change (64+((2:ℕ):ℝ))/100 ≤ r
      unfold t at h₀
      norm_num
      linarith only [h₀,h₂]
    · change r ≤ (65+((2:ℕ):ℝ))/100
      norm_num
      linarith only [hu]

def outerPlane67 (H : ℝ) (u : V19) : ℝ :=
  4445/(256*H) - 32/H * Literal.SideCopy.lin price u

theorem lateNonnegative67 {x : V19} {r H : ℝ} (hH : 0 < H) (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (hl : 16/25 ≤ r) (hu : r ≤ 67/100) (s : D) :
    0 ≤ outerPlane67 H (sign change s (fun j => r/(8/25)*x j)) := by
  obtain ⟨k,h₁,h₂⟩ := lateWindow67 hl hu
  have h := selectedPlane67 hx hc k h₁ h₂ s
  rw [outerPlane67, sub_nonneg, div_mul_eq_mul_div, show 4445/(256*H) = 4445/256/H by field_simp]
  exact div_le_div_of_nonneg_right h hH.le
end
end Thomson.Frame33.Parity.SideHalf
#print axioms Thomson.Frame33.Parity.SideHalf.lateWindow67
#print axioms Thomson.Frame33.Parity.SideHalf.lateNonnegative67

#print axioms Thomson.Frame33.Parity.SideHalf.selectedCost67



namespace Thomson.Frame33.Parity.SideExtra
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000


def selectedKey67 (k : Fin 3) (s : D) : Fin 192 :=
  let j := ([164,176,176] :
    List Nat).getD k.val 0
  ⟨108 + (j-108)%81 + (poseId s).val, by omega⟩

theorem selectedCost67 : ∀ k : Fin 3, ∀ s : D,
    lo (selectedKey67 k s) ≤ 64+k.val ∧
    index (selectedKey67 k s) = (⟨4+(poseId s).val, by omega⟩ : Fin 8) ∧
    0 ≤ cost (selectedKey67 k s) ∧
    (65+(k.val:ℤ)) * (100000 * cost (selectedKey67 k s) + PoseData.grid) * 256 ≤
      9438 * 100000 * PoseData.grid := by decide +kernel


theorem selectedPlane67 {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x))
    (k : Fin 3) (hl : (64+(k.val:ℝ))/100 ≤ r) (hu : r ≤ (65+(k.val:ℝ))/100) (s : D) :
    32 * Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) ≤ 9438/256 := by
  obtain ⟨ha,hb,hp,hq⟩ := selectedCost67 k s
  have he : Literal.lowerEdge (selectedKey67 k s) ≤ r := by
    apply le_trans _ hl
    unfold Literal.lowerEdge
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast ha
  have hm := hc.late _ he
  rw [hb] at hm
  change Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) ≤
    Literal.threshold (selectedKey67 k s) at hm
  have hcost : (0:ℝ) ≤ cost (selectedKey67 k s) := by exact_mod_cast hp
  have hden : (0:ℝ) < PoseData.grid := by norm_num [PoseData.grid]
  have hnon : (0:ℝ) ≤ Literal.threshold (selectedKey67 k s) + 1/100000 :=
    add_nonneg (div_nonneg hcost hden.le) (by norm_num)
  have hpaid : (65+(k.val:ℝ)) * (Literal.threshold (selectedKey67 k s) + 1/100000) ≤ 9438/256 := by
    have hcst : (65+(k.val:ℝ)) * (100000 * (cost (selectedKey67 k s):ℝ) + (PoseData.grid:ℝ)) * 256 ≤
        9438 * 100000 * (PoseData.grid:ℝ) := by exact_mod_cast hq
    unfold Literal.threshold
    field_simp
    linarith only [hcst]
  have ha' : Literal.SideCopy.lin price (sign change s x) ≤
      Literal.threshold (selectedKey67 k s) + 1/100000 := by
    linarith only [error hx s,hm]
  have hscale : Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin price (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr0 : 0 ≤ r := le_trans (by positivity) hl
  rw [hscale,← mul_assoc]
  exact ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hu] : 32 * (r/(8/25)) ≤ 65+(k.val:ℝ)) hnon)).trans hpaid


def outerPlane67 (H : ℝ) (u : V19) : ℝ :=
  9438/(256*H) - 32/H * Literal.SideCopy.lin price u

theorem lateNonnegative67 {x : V19} {r H : ℝ} (hH : 0 < H) (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (hl : 16/25 ≤ r) (hu : r ≤ 67/100) (s : D) :
    0 ≤ outerPlane67 H (sign change s (fun j => r/(8/25)*x j)) := by
  obtain ⟨k,h₁,h₂⟩ := Thomson.Frame33.Parity.SideHalf.lateWindow67 hl hu
  have h := selectedPlane67 hx hc k h₁ h₂ s
  rw [outerPlane67, sub_nonneg, div_mul_eq_mul_div, show 9438/(256*H) = 9438/256/H by field_simp]
  exact div_le_div_of_nonneg_right h hH.le
end
end Thomson.Frame33.Parity.SideExtra
#print axioms Thomson.Frame33.Parity.SideExtra.lateNonnegative67

#print axioms Thomson.Frame33.Parity.SideExtra.selectedCost67

