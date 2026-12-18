import Seam731

namespace Thomson.R731
open Finset
noncomputable section

/-- The mean second Chebyshev moment of the 110 ordered distinct pairs. -/
def pairT2 (p : Sites) : ℝ :=
  (∑ i, ∑ j ∈ univ.erase i, (2 * (arcDot (p i) (p j))^2 - 1)) / 110

/-- Literal coefficient convention in linroot/s2_check.py, physical_obj.
Only the off-diagonal population enters pairT2, whereas harmonic2 includes self pairs. -/
def dualObjective (p : Sites) : ℝ := -77/2 - 165/2 * pairT2 p

theorem raw_is_negative_S2 (p : Sites) (hu : ∀ i, ∑ k, p i k ^ 2 = 1) :
    dualObjective p = -harmonic2 p := by
  let h := fun i j => (3*(arcDot (p i) (p j))^2-1)/2
  let c := fun i j => 2*(arcDot (p i) (p j))^2-1
  have hd (i) : arcDot (p i) (p i) = 1 := by simpa only [arcDot,sq] using hu i
  have row (i : Fin 11) : (∑ j, h i j) = 7/2 + 3/4 * ∑ j ∈ univ.erase i, c i j := by
    have hp (j : Fin 11) : h i j = 1/4 + 3/4*c i j := by unfold c h; ring
    rw [← sum_erase_add _ (h i) (mem_univ i)]
    have hi : h i i = 1 := by norm_num [h,hd]
    rw [hi]
    simp only [hp,sum_add_distrib,← mul_sum,sum_const,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    <;> ring
  change -77/2 - 165/2 * ((∑ i, ∑ j ∈ univ.erase i, c i j) / 110) = -(∑ i, ∑ j, h i j)
  simp only [row,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  <;> ring

theorem harmonic_from_price (p : Sites) (hu : ∀ i, ∑ k, p i k ^ 2 = 1)
    (price : -0.119900252590087 ≤ dualObjective p) :
    harmonic2 p ≤ 0.119900252590087 := by
  rw [raw_is_negative_S2 p hu] at price
  exact neg_le_neg_iff.mp price
end
end Thomson.R731
#print axioms Thomson.R731.raw_is_negative_S2
#print axioms Thomson.R731.harmonic_from_price
