import EdgeLinear
import Centroid
namespace Thomson.FixedRows.B6.Coin
open GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Combined SignedFit Recip
def tri (p : Config) (f : ℝ → ℝ → ℝ → ℝ) :=
  orbit (fun u : Inj 3 => f (angle p (u 0) (u 1)) (angle p (u 0) (u 2)) (angle p (u 1) (u 2)))

theorem tri_sum (p : Config) (f : ℝ → ℝ → ℝ → ℝ) :
    (∑ i, ∑ j ∈ other i, ∑ k ∈ (other i).erase j,
         f (angle p i j) (angle p i k) (angle p j k)) = 990 * tri p f := by
  have ht := three_direct (fun i j k => f (angle p i j) (angle p i k) (angle p j k))
  rw [duo,sum_filter,Fintype.sum_prod_type] at ht
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i _ => ?_
  rw [no_diag,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have hz : (other i).erase j = sites i j := by ext k;simp [other,sites,ne_comm,and_comm]
  rw [←no_diag,hz]
  simp only [ne_comm]

theorem mean_const (p : Config) (c : ℝ) : mean p (fun _ => c) = c := by
  simp only [mean,sum_const,other_card,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast;ring

theorem linear (p : Config) (f g : ℝ → ℝ) :
    mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp only [mean,sum_add_distrib,add_div]

theorem times (p : Config) (c : ℝ) (f : ℝ → ℝ) :
    mean p (fun x => c * f x) = c * mean p f := by
  simp only [mean,←mul_sum,mul_div_assoc]

theorem tri_left (p : Config) (f : ℝ → ℝ) :
    tri p (fun x _ _ => f x) = mean p f := by
  have ht := tri_sum p (fun x _ _ => f x)
  have hs (i j : PairEdge.Site) (hj : j ∈ other i) :
      (∑ _k ∈ (other i).erase j, f (angle p i j)) = 9 * f (angle p i j) := by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj,other_card]
    norm_num
  have hh : (∑ i, ∑ j ∈ other i, 9 * f (angle p i j)) =
      990 * tri p (fun x _ _ => f x) :=
    (sum_congr rfl fun i _ => sum_congr rfl fun j hj => (hs i j hj).symm).trans ht
  simp only [←mul_sum] at hh
  change _ = (∑ i, ∑ j ∈ other i, f (angle p i j))/110
  linear_combination -hh/990

theorem neighbor_cost (p : Config) (a b : ℝ) (f : ℝ → ℝ) :
    Neighbor.row (angle p) a b f =
    mean p (fun x => f x * (b - Neighbor.score a x)) -
    9 * tri p (fun x y _ => f x * Neighbor.score a y) := by
  have h (i j : PairEdge.Site) (hj : j ∈ other i) :
      f (angle p i j) * (b-Neighbor.load a (angle p) i) =
      f (angle p i j) * (b-Neighbor.score a (angle p i j)) -
        ∑ k ∈ (other i).erase j, f (angle p i j) * Neighbor.score a (angle p i k) := by
    rw [Neighbor.load,show Neighbor.other = other from rfl,← add_sum_erase _ _ hj,←mul_sum];ring
  have ht := tri_sum p (fun x y _ => f x * Neighbor.score a y)
  rw [Neighbor.row,show Neighbor.other = other from rfl]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j hj]
  simp only [sum_sub_distrib,ht]
  unfold mean angle
  ring

theorem signed_cost (p : Config) (k : ℕ) :
    momentRow p k = mean p (fun x => cheb k x * ((1+x)/2 * Fr x)) +
      9 * tri p (fun x y z => cheb k x * (z - x*y) * q3 y) := by
  have ht := tri_sum p (fun x y z => cheb k x * (z - x*y) * q3 y)
  have h (i j : PairEdge.Site) : angle p j i = angle p i j := dot_comm _ _
  have hm (i j : PairEdge.Site) :
      cheb k (angle p i j) * direction p i j =
      cheb k (angle p i j) * ((1+angle p i j)/2 * Fr (angle p i j)) +
      ∑ l ∈ (other i).erase j, cheb k (angle p i j) *
        (angle p j l - angle p i j * angle p i l) * q3 (angle p i l) := by
    simp only [direction,mul_add,mul_sum,projection,h i j,mul_assoc]
  unfold momentRow
  simp only [hm,sum_add_distrib,ht]
  unfold angle mean
  ring

theorem cent_cost (p : Config) (s : OnUnitSphere p) :
    cent p = mean p (fun x => q1 x * (1+x)) + 9 * tri p (fun x y _ => q1 x * y) := by
  have h (i j : PairEdge.Site) (hj : j ∈ other i) :
      ydot p i * q1 (angle p i j) =
      q1 (angle p i j) * (1+angle p i j) +
      ∑ k ∈ (other i).erase j, q1 (angle p i j) * angle p i k := by
    rw [ydot_eq, ←add_sum_erase _ _ (mem_univ i),
      show angle p i i = 1 from dot_unit s i,show (univ : Finset PairEdge.Site).erase i = other i from rfl,
      ←add_sum_erase _ _ hj,←mul_sum]
    ring
  have ht := tri_sum p (fun x y _ => q1 x * y)
  rw [cent,sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j hj]
  simp only [sum_add_distrib,ht]
  unfold mean angle
  ring
end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.cent_cost
#print axioms Thomson.FixedRows.B6.Coin.signed_cost
#print axioms Thomson.FixedRows.B6.Coin.neighbor_cost
