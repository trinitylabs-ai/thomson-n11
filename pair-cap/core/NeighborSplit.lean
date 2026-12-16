import NeighborBudget
namespace Thomson.Neighbor
open Finset
noncomputable section
set_option maxHeartbeats 900000

def first (x : ℝ) := x
def second (x : ℝ) := (3*x^2-1)/2
def average (t : S → S → ℝ) (f : ℝ → ℝ) :=
  (∑ i, ∑ j ∈ other i, f (t i j)) / 110

theorem with_diag (t : S → S → ℝ) (hd : ∀ i, t i i = 1) (f : ℝ → ℝ) (he : f 1 = 1) :
    ∑ i, ∑ j, f (t i j) = 110 * (1/10 + average t f) := by
  have r (i : S) : (∑ j, f (t i j)) = 1 + ∑ j ∈ other i, f (t i j) := by
    conv_lhs => rw [← add_sum_erase _ _ (mem_univ i),hd,he]
    rfl
  simp only [r,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,average]
  push_cast;ring

theorem allocation (t : S → S → ℝ) (hd : ∀ i, t i i = 1) :
    6/100000000 * global t =
      1320/100000000*(1/10+average t first) +
       440/100000000*(1/10+average t second) := by
  have h (x : ℝ) : kernel x = 2 * first x + (2/3)*second x := by
    unfold kernel first second;ring
  have h1 := with_diag t hd first rfl
  have h2 := with_diag t hd second (by norm_num [second])
  simp only [global,h,sum_add_distrib,←mul_sum,h1,h2]
  ring

def budgetRest (a b c : ℝ) :=
  ((num1:ℝ)/den1 - 409/100000000)*a + ((num2:ℝ)/den2 - 630/100000000)*b +
  ((num3:ℝ)/den3 - 268/100000000)*c

theorem cover_real (p : S → Vec) (hs : ∀ i, ∑ k, (p i k)^2 = 1)
    (hc : ∀ i j, i ≠ j → -1 ≤ ip (p i) (p j) ∧ ip (p i) (p j) ≤ 29/50)
    (h1 : 0 ≤ 1/10+average (fun i j => ip (p i) (p j)) first)
    (h2 : 0 ≤ 1/10+average (fun i j => ip (p i) (p j)) second)
    {c : ℝ} (h3 : 0 ≤ c) :
    let t := fun i j => ip (p i) (p j)
    0 ≤ money t cuts + budgetRest (1/10+average t first) (1/10+average t second) c := by
  let t := fun i j => ip (p i) (p j)
  have hd (i : S) : t i i = 1 := by simpa only [ip,t,pow_two] using hs i
  have h0 := account p hs hc
  change 0 ≤ money t cuts + 6/100000000 * global t at h0
  rw [allocation t hd] at h0
  refine h0.trans (add_le_add le_rfl ?_)
  have g1 : (1320:ℝ)/100000000 ≤ (num1:ℝ)/den1 - 409/100000000 := by norm_num [num1,den1]
  have g2 : (440:ℝ)/100000000 ≤ (num2:ℝ)/den2 - 630/100000000 := by norm_num [num2,den2]
  have g3 : 0 ≤ (num3:ℝ)/den3 - 268/100000000 := by norm_num [num3,den3]
  exact (add_le_add (mul_le_mul_of_nonneg_right g1 h1)
    (mul_le_mul_of_nonneg_right g2 h2)).trans (le_add_of_nonneg_right (mul_nonneg g3 h3))

end
end Thomson.Neighbor
#print axioms Thomson.Neighbor.cover_real
