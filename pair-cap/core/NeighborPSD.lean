import Neighbors

namespace Thomson.Neighbor
noncomputable section
open Finset
set_option maxHeartbeats 1400000
abbrev Vec := Fin 3 → ℝ
def ip (x y : Vec) := ∑ k, x k * y k
def dev (x : Vec) (k l : Fin 3) := x k*x l - if k = l then 1/3 else 0

theorem identity (x y : Vec) (hx : ∑ k, (x k)^2 = 1) (hy : ∑ k, (y k)^2 = 1) :
    kernel (ip x y) = 2 * (∑ k, x k * y k) + ∑ k, ∑ l, dev x k l * dev y k l := by
  have h (k : Fin 3) : (∑ l, dev x k l * dev y k l) =
      x k * y k * ip x y - (x k)^2/3 - (y k)^2/3 + 1/9 := by
    have e (l : Fin 3) : dev x k l * dev y k l =
        x k * y k * (x l*y l) +
        if k=l then -(x k)^2/3 - (y k)^2/3 + 1/9 else 0 := by
      by_cases eq : k=l
      · subst l; simp [dev];ring
      · simp [dev,eq];ring
    simp only [e,sum_add_distrib,←mul_sum,ip]
    simp;ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,sum_const]
  simp only [div_eq_mul_inv,←sum_mul,hx,hy]
  simp only [kernel,ip,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  ring

theorem squares {ι : Type} [Fintype ι] (f : S → ℝ) (V : S → ι → ℝ) :
    0 ≤ ∑ i, ∑ j, f i * f j * (∑ k, V i k * V j k) := by
  let F (k : ι) := ∑ i, f i * V i k
  have h : 0 ≤ ∑ k, F k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  refine h.trans_eq ?_
  simp only [F,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem gram_psd (p : S → Vec) (hp : ∀ i, ∑ k, (p i k)^2 = 1) :
    PSD (fun i j => ip (p i) (p j)) := by
  intro f
  have h := squares f (fun i (v : Fin 3 × Fin 3) => dev (p i) v.1 v.2)
  simp only [Fintype.sum_prod_type] at h
  have ht := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (squares f p)) h
  have he (i j : S) : f i * f j * kernel (ip (p i) (p j)) =
      2 * (f i * f j * (∑ k, p i k*p j k)) +
        f i * f j * ∑ k, ∑ l, dev (p i) k l * dev (p j) k l := by
    rw [identity _ _ (hp _) (hp _)]
    ring
  simp only [he,sum_add_distrib,←mul_sum]
  exact ht

end
end Thomson.Neighbor
#print axioms Thomson.Neighbor.gram_psd
