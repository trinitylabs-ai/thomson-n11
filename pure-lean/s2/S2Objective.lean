import S2Domain
import Objective731
import BatchPairProj

/-! Reconcile the T24 raw coordinate, the 55 unordered edges, and 110 ordered pairs.
The two residual allowances are spent only once, at the final scalar comparison. -/
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Collection Thomson.PairModel Thomson.Sem
open Thomson.DelaunayHandoff Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem sample2 {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p) :
    Four.sample p 2 = pairT2 p := by
  change mixedValue p (0,0,2) = _
  rw [mixed_one hs hc,pair_marginal hs hc]
  have o := orient_edges (fun i j => cheb 2 (dot (p i) (p j)))
    (fun i j => congrArg (cheb 2) (dot_comm (p i) (p j)))
  have er (i : Fin 11) : univ.erase i = univ.filter (fun j => i ≠ j) := by
    ext j
    simp [ne_comm]
  have t (x : ℝ) : cheb 2 x = 2*x^2-1 := by
    change 2*x*x-1 = _
    ring
  simp only [t] at o
  simp only [pairT2,er,sum_filter,t,dt]
  change _ = (∑ i, ∑ j, if i ≠ j then 2*dot (p i) (p j)^2 - 1 else 0)/110
  rw [o]
  ring

theorem pay {kh k4 kt det projD low c u a l s : ℝ}
    (dh : 0 ≤ kh) (d4 : 0 ≤ k4) (dt : 0 ≤ kt) (dv : det = 0)
    (db : kh + (k4 + (det + (-projD + 0))) ≤ (1:ℕ) / (100000000:ℝ))
    (bridge : projD = low)
    (tb : low + (kt + (c + (-u + 0))) ≤ (19:ℕ) / (100000000:ℝ))
    (lh : 0 ≤ l) (sh : 0 ≤ s) (sb : a + (-l + (-u + (-s + 0))) = 0) :
    c ≤ a + 1/5000000 := by
  push_cast at db tb
  linarith only [dh,d4,dt,dv,db,bridge,tb,lh,sh,sb]

theorem price_limit {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (he : energy p ≤ comparisonU)
    (h : 5805421394657280/4135515017023873 * Four.sample p 2 ≤
         8310730317513319/8271030034047746 * (energy p - comparisonU) +
         70368744177664/4135515017023873 * (0.1199-77/2)) :
    harmonic2 p ≤ 0.1199 := by
  rw [sample2 hs hc] at h
  have obj := raw_is_negative_S2 p hs
  unfold dualObjective at obj
  linarith only [obj,he,h]
end
end Thomson.R731.Sq
#print axioms Thomson.R731.Sq.sample2
#print axioms Thomson.R731.Sq.price_limit
