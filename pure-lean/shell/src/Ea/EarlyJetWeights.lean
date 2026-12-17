import EarlyJetAlign
namespace Thomson.EarlyJet.Packed
open Finset Packet
noncomputable section
set_option maxHeartbeats 750000

abbrev Dir := C → ℝ
def w (p : C) := (weight p:ℝ)/Ω
def W (u : Dir) := ∑ p, w p * u p ^ 2
def Z3 (p q r : C) := w p * (w q + w r) / 2
def R1 (p : C) := (Q1 p:ℝ) / (scale:ℝ)^2
def R2 (p q : C) := (Q2 p q:ℝ) / (2 * (scale:ℝ)^4)
def R3 (p q r : C) := (Q3 p q r:ℝ) / (6 * (scale:ℝ)^5)
def O (p q : C) := if p=q then (0:ℝ) else |R2 p q|

theorem sPos : 0 < (scale:ℝ) := by norm_num [scale]
theorem mPos : 0 < (m:ℝ) := by norm_num [m]
theorem wPos : 0 < (Ω:ℝ) := by norm_num [Ω]
theorem min_weight (p : C) : 39/1000 ≤ w p := by
  unfold w
  rw [div_le_div_iff₀ (by norm_num) wPos]
  have h : 39 * (Ω:ℝ) ≤ 1000 * (weight p:ℝ) := by exact_mod_cast (denom.2 p).1
  linarith
theorem w_pos (p : C) : 0 < (weight p:ℝ) := by
  have h := (denom.2 p).1
  have h' : (0:ℤ) < Ω := by decide +kernel
  exact_mod_cast (by omega : (0:ℤ) < weight p)
theorem min_W {u : Dir} (hu : (∑ i, u i ^ 2) = 1) : 39/1000 ≤ W u := by
  have hx := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (min_weight i) (sq_nonneg (u i)))
  rw [← mul_sum,hu,mul_one] at hx
  exact hx

theorem sumFrac {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ℝ) :
    (∑ i, a i) / b = ∑ i, a i / b := by simp only [div_eq_mul_inv, sum_mul]

theorem estimate1 (h : Register) {u : Dir} (hu : (∑ i, u i ^ 2) = 1) :
    -(216/10^9) ≤ ∑ i, R1 i * u i := by
  have hs : (∑ i, R1 i ^ 2) ≤ (216/10^9)^2 := by
    have hp : (∑ i, (Q1 i:ℝ) ^ 2) * 10^18 ≤ 216^2 * (scale:ℝ)^4 := by exact_mod_cast price1 h
    unfold R1
    simp only [div_pow,← sumFrac,← pow_mul]
    rw [div_le_div_iff₀ (pow_pos sPos _) (by norm_num)]
    exact hp
  have hb := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (R1 i + 216/10^9*u i))
  simp only [add_sq, mul_pow, sum_add_distrib, mul_assoc, ← mul_sum] at hb
  have hz (i : C) : R1 i * (216/10^9*u i) = 216/10^9*(R1 i*u i) := by ring
  simp only [hz,← mul_sum,hu] at hb
  linarith

theorem offdiag (h : Register) (i j : C) : O i j = O j i := by
  unfold O R2
  simp only [(price2 h i).1 j, eq_comm (a:=i)]
theorem diag (h : Register) (i : C) :
    w i + ∑ j, O i j ≤ R2 i i := by
  have ht := (price2 h i).2
  have hf : ((Q2 i i:ℝ) - ∑ j, if i=j then 0 else |(Q2 i j:ℝ)|) * (Ω:ℝ)
      ≥ (weight i:ℝ) * (2 * (scale:ℝ)^4) := by exact_mod_cast ht
  have hs := sPos
  have hpos : 0 < 2 * (scale:ℝ)^4 := by positivity
  have he (j : C) : O i j = (if i=j then 0 else |(Q2 i j:ℝ)|) / (2 * (scale:ℝ)^4) := by
    unfold O R2
    split_ifs
    · rw [zero_div]
    · rw [abs_div,abs_of_pos hpos]
  simp only [he,← sumFrac]
  unfold R2 w
  rw [← le_sub_iff_add_le,← sub_div,div_le_div_iff₀ wPos hpos]
  exact hf

private theorem cross (x a b : ℝ) : -|x| *(a^2+b^2) ≤ 2*x*a*b := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (a+b))]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (a-b))]

theorem estimate2 (h : Register) (u : Dir) :
    W u ≤ ∑ i, ∑ j, R2 i j*u i*u j := by
  have h0 : W u + ∑ i, ∑ j, O i j * (u i)^2 ≤ ∑ i, R2 i i*(u i)^2 := by
    have ht := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (diag h i) (sq_nonneg (u i)))
    simpa only [add_mul,sum_mul,sum_add_distrib,W] using ht
  have h1 : (∑ i, ∑ j, O i j * u j ^ 2) = ∑ i, ∑ j, O i j * u i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [offdiag h]
  have h2 (i j : C) : 2*(if i=j then R2 i i*u i^2 else 0) ≤
      2*(R2 i j*u i*u j) + O i j*u i^2 + O i j*u j^2 := by
    unfold O
    split_ifs with he
    · subst j; ring_nf; exact le_rfl
    · linarith only [cross (R2 i j) (u i) (u j)]
  have h3 := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h2 i j))
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq,mem_univ,if_true,h1] at h3
  linarith only [h0,h3]

end
end Thomson.EarlyJet.Packed
