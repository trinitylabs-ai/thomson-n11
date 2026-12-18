import S2Objective
import S2Sound
import S2Det63
import S2Cross

namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Collection Thomson.PairModel Thomson.Sem
open Thomson.FixedRows.B6 Thomson.Radix.Collection.B6
open Thomson.DelaunayHandoff
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

theorem objective_scalar {p : Configuration 11} (hc : NoCollisions p) :
    price (nu p) scaleA =
      8310730317513319/8271030034047746 * (energy p - comparisonU) +
      70368744177664/4135515017023873 * (0.1199-77/2) - 1/5000000 := by
  rw [← nu_obj p]
  norm_num [price,scaleA,value,nu_one hc,comparisonU]
  <;> ring

theorem objective_cost (p : Configuration 11) : price (Four.sample p) cost =
    5805421394657280/4135515017023873 * Four.sample p 2 := by
  norm_num [price,cost,value]
  <;> ring

/-- No ideal, harmonic or localizing coefficient is taken on trust. The three
positivity arguments are discharged in the small assembly module. -/
theorem ceiling {p : Configuration 11} {m : ℝ} {e : Edge} (hp : Support w p m e)
    (he : energy p ≤ comparisonU)
    (ph : 0 ≤ price (DX p e) Fan.S2Pay.kernel)
    (pf : 0 ≤ price (DX p e) Cold4.tetra)
    (pt : 0 ≤ price (Four.sample p) t24) :
    harmonic2 p ≤ 0.1199 := by
  have hs := hp.unit
  have hc := hp.separated
  have dz : price (DX p e) detArm = 0 := by
    rw [price,Ideal.built_zero hs e finalPrice,zero_div]
  have hd := bound dCheck (DX p e) (supportDX hp)
  have ht := bound tCheck (Four.sample p) (sample_bound hs)
  simp only [dList,total,neg_price] at hd
  simp only [tList,total,neg_price] at ht
  have hl : 0 ≤ price (nu p) legA := pay_curve hs hc hleg
  have hu : price (nu p) uA = price (Four.sample p) univRow := single_price hs hc small
  have hz : 0 ≤ price (nu p) scalarRow := by
    rw [price]
    exact div_nonneg (polynomial hp (by norm_num [w]) intervals) (Nat.cast_nonneg _)
  have st := tested (nu p) coeffOK
  simp only [scalarList,total,neg_price,hu] at st
  have h := pay ph pf pt dz hd (transfer p e crossing) ht hl hz st
  rw [objective_cost,objective_scalar hc,sub_add_cancel] at h
  exact price_limit hs hc he h
end
end Thomson.R731.Sq
#print axioms Thomson.R731.Sq.ceiling
