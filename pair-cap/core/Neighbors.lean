import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Aggregate accounting for nine neighbor cuts, independent of the
coefficient representation. Keep the normalization of all 110 ordered
edges even when one site has unusually many close neighbors. -/
namespace Thomson.Neighbor
open Finset
noncomputable section
set_option maxHeartbeats 900000

abbrev S := Fin 11
def other (i : S) := (univ : Finset S).erase i
def kernel (x : ℝ) := (1+x)^2 - 4/3
def global (t : S → S → ℝ) := ∑ i, ∑ j, kernel (t i j)
def score (a x : ℝ) := ((x-a)/(29/50-a))*((1+x)/(79/50))^8
def load (a : ℝ) (t : S → S → ℝ) (i : S) := ∑ j ∈ other i, score a (t i j)
def row (t : S → S → ℝ) (a b : ℝ) (w : ℝ → ℝ) :=
  (∑ i, ∑ j ∈ other i, w (t i j)*(b-load a t i)) / 110

theorem score_le {a x : ℝ} (ha : a < 29/50) (hx : -1 ≤ x) (hu : x ≤ 29/50) :
    score a x ≤ ((1+x)/(79/50))^2 := by
  have h0 : 0 ≤ (1+x)/(79/50) := by linarith only [hx]
  have h1 : (1+x)/(79/50) ≤ 1 := by linarith only [hu]
  have hh : (x-a)/(29/50-a) ≤ 1 :=
    (div_le_one (sub_pos.mpr ha)).mpr (by linarith only [hu])
  exact (mul_le_of_le_one_left (pow_nonneg h0 8) hh).trans
    (pow_le_pow_of_le_one h0 h1 (by decide))

theorem neighbors_le {a : ℝ} (ha : a < 29/50) (t : S → S → ℝ)
    (hc : ∀ i j, i ≠ j → -1 ≤ t i j ∧ t i j ≤ 29/50) (i : S) :
    load a t i ≤ 10 ∧ load a t i * (79/50)^2 ≤ ∑ j ∈ other i, (1+t i j)^2 := by
  have he (j : S) (hj : j ∈ other i) := hc i j (mem_erase.mp hj).1.symm
  have hh (j : S) (hj : j ∈ other i) :=
    score_le ha (he j hj).1 (he j hj).2
  constructor
  · have hl : load a t i ≤ ∑ _ ∈ other i, (1:ℝ) := by
      refine sum_le_sum fun j hj => (hh j hj).trans ?_
      have hu := he j hj
      exact pow_le_one₀ (by linarith only [hu.1]) (by linarith only [hu.2])
    simpa [other] using hl
  · unfold load
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have h := hh j hj
    rw [div_pow] at h
    exact (le_div_iff₀ (by norm_num)).mp h

def PSD (t : S → S → ℝ) := ∀ f : S → ℝ,
  0 ≤ ∑ i, ∑ j, f i * f j * kernel (t i j)

theorem total_nn (t : S → S → ℝ) (hp : PSD t) : 0 ≤ global t := by
  simpa [global] using hp (fun _ => 1)

theorem tilted (t : S → S → ℝ) (hs : ∀ i j, t i j = t j i) (hd : ∀ i, t i i = 1)
    (hp : PSD t) (u : S) :
    (∑ j, kernel (t u j)) - 2/3 ≤ global t := by
  let d (i : S) : ℝ := if i = u then 1/2 else 0
  have h := hp (fun i => 1-d i)
  have e (i j : S) : (1-d i)*(1-d j)*kernel (t i j) = kernel (t i j) -
      d i*kernel (t i j) - d j*kernel (t i j) + d i*(d j*kernel (t i j)) := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  have k (f : S → ℝ) : (∑ i, d i * f i) = 1/2*f u := by simp [d,ite_mul]
  simp_rw [k] at h
  have z : (∑ i, 1/2 * kernel (t i u)) = 1/2 * ∑ i, kernel (t u i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hs i u]
  rw [z,hd] at h
  have hh : kernel 1 = 8/3 := by norm_num [kernel]
  rw [hh] at h
  unfold global
  linarith only [h]

theorem row_lower (t : S → S → ℝ) (hs : ∀ i j, t i j = t j i) (hd : ∀ i, t i i = 1)
    (hp : PSD t) (hc : ∀ i j, i ≠ j → -1 ≤ t i j ∧ t i j ≤ 29/50)
    {a b : ℝ} (ha : a < 29/50) (hb : 5 ≤ b)
    {w : ℝ → ℝ} (hw : ∀ x, -1 ≤ x → x ≤ 29/50 → 0 ≤ w x ∧ w x ≤ 1) :
    -(global t / 2) ≤ row t a b w := by
  have h0 := total_nn _ hp
  have h (i : S) (j : S) (hj : j ∈ other i) :
      -(global t / 2) ≤ w (t i j)*(b-load a t i) := by
    have he := hc i j (mem_erase.mp hj).1.symm
    have hq := hw _ he.1 he.2
    by_cases hm : load a t i ≤ b
    · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg hq.1 (sub_nonneg.mpr hm))
    obtain ⟨hlo,hhi⟩ := neighbors_le ha t hc i
    have ht := tilted t hs hd hp i
    unfold kernel at ht
    rw [← add_sum_erase _ _ (mem_univ i),hd,sum_sub_distrib,sum_const] at ht
    change (1+1:ℝ)^2-4/3 + ((∑ j ∈ other i, (1+t i j)^2) -
      (other i).card • (4/3:ℝ)) - 2/3 ≤ global t at ht
    have hn : (other i).card = 10 := by simp [other]
    rw [hn,nsmul_eq_mul] at ht
    push_cast at ht
    have hf := mul_le_mul_of_nonpos_right hq.2 (sub_nonpos.mpr (le_of_not_ge hm))
    linarith only [ht,hhi,hb,hf,h0]
  unfold row
  have hm := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := other i) fun j hj => h i j hj
  have hn (i : S) : (other i).card = 10 := by simp [other]
  simp only [sum_const, hn, nsmul_eq_mul, card_univ,Fintype.card_fin] at hm
  push_cast at hm
  linarith only [hm]

end
end Thomson.Neighbor
#print axioms Thomson.Neighbor.row_lower
