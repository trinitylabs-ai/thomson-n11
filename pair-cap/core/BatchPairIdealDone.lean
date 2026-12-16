import BatchPairIdeal
import PairModelIdealParts14

-- Begin PairModelIdealDone.lean

namespace Thomson.Radix.Ideal
open Thomson.PairModel Thomson.PairEdge Thomson.Radix.Collection Thomson.Radix.Collection.B6
noncomputable section
set_option maxHeartbeats 1100000

theorem agrees_eval {u v : Vec} (h : agrees u v) (x : ℕ → ℝ) :
    value x u = value x v := by
  have he := zero_eval x _ h
  rw [join_eval,value_scale,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem built_zero {p : Config} (hp : OnUnitSphere p) (e : Edge) {v : Vec} (h : Built v) :
    value (DX p e) v = 0 := by
  induction h with
  | start js v hv hc => rw [← agrees_eval hc,sorted_eval,series_zero hp e js hv]
  | add w _ _ hc hu hv => rw [← agrees_eval hc,join_eval,hu,hv,add_zero]

theorem det_zero {p : Config} (hp : OnUnitSphere p) (e : Edge) :
    price (DX p e) det = 0 := by
  rw [price,built_zero hp e finalPrice,zero_div]

end
end Thomson.Radix.Ideal
#print axioms Thomson.Radix.Ideal.det_zero
