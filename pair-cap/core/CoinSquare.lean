import CoinMeans
namespace Thomson.FixedRows.B6.Coin
open GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem tang_cross (p : Config) (s : OnUnitSphere p) (i j k : PairEdge.Site) :
    ∑ c, tang p i j c * tang p i k c = angle p j k - angle p i j * angle p i k := by
  have h (c : Fin 3) : tang p i j c * tang p i k c =
      p j c*p k c - angle p i j*(p i c*p k c) - angle p i k*(p i c*p j c) +
        (angle p i j*angle p i k)*(p i c)^2 := by
    unfold tang angle;ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,s i]
  unfold angle dot; ring

theorem project2 (p : Config) (s : OnUnitSphere p) (q : ℝ → ℝ) (i : PairEdge.Site) :
    (∑ c, (projected p q i c)^2) =
     ∑ j ∈ other i, (q (angle p i j)^2 * (1 - angle p i j ^ 2) +
       ∑ k ∈ (other i).erase j, q (angle p i j)*q (angle p i k) *
        (angle p j k-angle p i j*angle p i k)) := by
  have g (c : Fin 3) : (projected p q i c)^2 =
      ∑ j ∈ other i, ∑ k ∈ other i, (q (angle p i j)*q (angle p i k)) *
        (tang p i j c * tang p i k c) := by
    rw [pow_two,projected,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    unfold angle;ring
  simp_rw [g]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  simp_rw [← mul_sum,tang_cross p s]
  rw [←add_sum_erase _ _ hj,show angle p j j = 1 from dot_unit s j];ring

theorem square_cost (p : Config) (s : OnUnitSphere p) (q b : ℝ → ℝ) :
    slack p q b =
      mean p (fun x => 1100 * b x - 110 * (q x ^ 2 * (1-x^2))) -
      990 * tri p (fun x y z => q x * q y * (z-x*y)) := by
  have ht := tri_sum p (fun x y z => q x * q y * (z-x*y))
  simp only [slack,project2 p s,sum_add_distrib,ht]
  unfold mean angle
  simp only [sum_sub_distrib,← mul_sum]
  ring

end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.square_cost
