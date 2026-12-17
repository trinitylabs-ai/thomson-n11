import SidePlaneLate
namespace Thomson.Frame33.Parity.SideHalf
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 2000000

theorem lateWindow {r : ℝ} (hl : 12/25 ≤ r) (hu : r ≤ 69/100) :
    ∃ k : Fin 21, (48 + (k.val:ℝ))/100 ≤ r ∧ r ≤ (49+(k.val:ℝ))/100 := by
  let t := 100*r - 48
  have ht : 0 ≤ t := by unfold t; linarith only [hl]
  let n := ⌊t⌋₊
  have h₀ : (n : ℝ) ≤ t := Nat.floor_le ht
  have h₁ : t < (n : ℝ)+1 := Nat.lt_floor_add_one t
  by_cases hn : n < 21
  · refine ⟨⟨n, hn⟩, ?_, ?_⟩
    · change (48+(n:ℝ))/100 ≤ r
      unfold t at h₀
      linarith only [h₀]
    · change r ≤ (49+(n:ℝ))/100
      unfold t at h₁
      linarith only [h₁]
  · have h₂ : (21:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
    refine ⟨⟨20, by decide⟩, ?_, ?_⟩
    · change (48+((20:ℕ):ℝ))/100 ≤ r
      unfold t at h₀
      norm_num
      linarith only [h₀,h₂]
    · change r ≤ (49+((20:ℕ):ℝ))/100
      norm_num
      linarith only [hu]

def outerPlane (H : ℝ) (u : V19) : ℝ :=
  729/(40*H) - 32/H * Literal.SideCopy.lin price u

theorem lateNonnegative {x : V19} {r H : ℝ} (hH : 0 < H) (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (hl : 12/25 ≤ r) (hu : r ≤ 69/100) (s : D) :
    0 ≤ outerPlane H (sign change s (fun j => r/(8/25)*x j)) := by
  obtain ⟨k,h₁,h₂⟩ := lateWindow hl hu
  have h := selectedPlane hx hc k h₁ h₂ s
  rw [outerPlane, sub_nonneg, div_mul_eq_mul_div, show 729/(40*H) = 729/40/H by field_simp]
  exact div_le_div_of_nonneg_right h hH.le
end
end Thomson.Frame33.Parity.SideHalf
#print axioms Thomson.Frame33.Parity.SideHalf.lateWindow
#print axioms Thomson.Frame33.Parity.SideHalf.lateNonnegative
