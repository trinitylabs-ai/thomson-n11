import EarlyJetJointSeries

namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
abbrev C₂ := C → C → ℝ
abbrev C₃ := C → C → C → ℝ
abbrev C₄ := C → C → C → C → ℝ

def power2 (f : C₂) (u : Dir) := ∑ p, ∑ q, f p q * (u p*u q)
def power3 (f : C₃) (u : Dir) := ∑ p, ∑ q, ∑ r, f p q r * (u p*u q*u r)
def power4 (f : C₄) (u : Dir) := ∑ p, ∑ q, ∑ r, ∑ s, f p q r s * (u p*u q*u r*u s)

theorem slide_left (f : C₃) :
    (∑ p, ∑ q, ∑ r, f q r p) = (∑ p, ∑ q, ∑ r, f p q r) := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem slide_right (f : C₃) :
    (∑ p, ∑ q, ∑ r, f r p q) = (∑ p, ∑ q, ∑ r, f p q r) := by
  exact (slide_left (fun p q r => f r p q)).symm

theorem rotate (f : C₃) (u : Dir) :
    power3 (fun a b c => f a b c + f b c a + f c a b) u =
      3*power3 f u := by
  let g : C₃ := fun p q r => f p q r * (u p*u q*u r)
  have ha (p q r : C) : (f p q r + f q r p + f r p q)*(u p*u q*u r) =
      g p q r + g q r p + g r p q := by unfold g;ring
  unfold power3
  simp only [ha,sum_add_distrib]
  rw [slide_left g,slide_right g]
  unfold g
  ring

theorem swap (f : C₄) (u : Dir) :
    power4 (fun a b c d => f a b c d + f a c b d + f b c a d) u =
      3*power4 f u := by
  let g : C₄ := fun p q r s => f p q r s * (u p*u q*u r*u s)
  have ha (p q r s : C) : (f p q r s + f p r q s + f q r p s)*(u p*u q*u r*u s) =
      g p q r s + g p r q s + g q r p s := by unfold g;ring
  have hb : (∑ p, ∑ q, ∑ r, ∑ s, g p r q s) = (∑ p, ∑ q, ∑ r, ∑ s, g p q r s) :=
    sum_congr rfl fun _ _ => sum_comm
  unfold power4
  simp only [ha,sum_add_distrib]
  rw [hb,slide_left (fun p q r => ∑ s, g p q r s)]
  unfold g
  ring

theorem prod₁ {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
theorem totalErr {f : C → ℝ} {k : ℝ} (h : ∀ p, |f p| ≤ k) :
    |∑ p, f p| ≤ 19*k :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) fun p _ => h p).trans_eq
    (by simp [C]))
theorem termErr {a b : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ 1) :
    |a*b| ≤ ε := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num [ε])).trans_eq (mul_one _)

variable {g : List ℕ} {u : Dir}
theorem low₂ (hu : (∑ i, u i ^ 2) = 1) (h : ok2 g) :
    -(1/10^8) ≤ power2 (exact2 g) u := by
  have hh : |power2 (exact2 g) u| ≤ 19*(19*ε) :=
    totalErr fun p => totalErr fun q => termErr (control2 h p q) (prod₁ (u_abs hu _) (u_abs hu _))
  exact (show -(1/10^8 : ℝ) ≤ -(19*(19*ε)) by norm_num [ε]).trans (abs_le.mp hh).1
theorem low₃ (hu : (∑ i, u i ^ 2) = 1) (h : ∀ p, ok3 g p) :
    -(1/10^7) ≤ power3 (exact3 g) u := by
  have hh : |3*power3 (exact3 g) u| ≤ 19*(19*(19*ε)) := by
    rw [←rotate]
    exact totalErr fun p => totalErr fun q => totalErr fun r =>
      termErr (control3 h p q r) (prod₁ (prod₁ (u_abs hu _) (u_abs hu _)) (u_abs hu _))
  unfold ε at hh
  linarith only [(abs_le.mp hh).1]
theorem low₄ (hu : (∑ i, u i ^ 2) = 1) (h : ∀ p q, ok4 g p q) :
    -(1/10^6) ≤ power4 (exact4 g) u := by
  have hh : |3*power4 (exact4 g) u| ≤ 19*(19*(19*(19*ε))) := by
    rw [←swap]
    exact totalErr fun p => totalErr fun q => totalErr fun r => totalErr fun s =>
      termErr (control4 h p q r s)
        (prod₁ (prod₁ (prod₁ (u_abs hu _) (u_abs hu _)) (u_abs hu _)) (u_abs hu _))
  unfold ε at hh
  linarith only [(abs_le.mp hh).1]
end
end Thomson.EarlyJet.Kro.Joint.Bank
