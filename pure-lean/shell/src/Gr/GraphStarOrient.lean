import GraphStarPhysical
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
open Finset Thomson.Solid Thomson.Solid.Jet
open Thomson.Solid.Filter (point coeff moments)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option Elab.async false
open Thomson.PairModel Thomson.DelaunayHandoff ThreePhysicalGraphs

theorem rev (p : Config) (x y : Edge) (l : ℕ) (s t : ℝ) :
    (edgeQuad p x.1 x.2 y.1 y.2).op false l s t =
    (edgeQuad p y.1 y.2 x.1 x.2).op false l t s := by
  have cr : (edgeQuad p x.1 x.2 y.1 y.2).cross s t =
      (edgeQuad p y.1 y.2 x.1 x.2).cross t s := by
    simp only [edgeQuad,Six.cross,six]
    rw [dot_rev (points p y.1) (points p x.1),
        dot_rev (points p y.1) (points p x.2),
        dot_rev (points p y.2) (points p x.1),
        dot_rev (points p y.2) (points p x.2)]
    ring
  simp only [Six.op,Six.part,Bool.false_eq_true,if_false,cr]
  refine sum_congr rfl fun i _ => ?_
  simp only [edgeQuad,six]
  ring

theorem reciprocal (p : Config) (c : ChannelRow) (hc : c.t.odd = false) (f g : Feature) :
    gramPrice p c.t f g = gramPrice p c.t g f := by
  unfold gramPrice
  rw [hc]
  congr 1
  unfold Jet.physical
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => ?_))
  unfold couple
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
  rw [rev p x y]
  simp only [edgeQuad,six]
  ring

theorem fromSingle (p : Config) (c : ChannelRow) (hc : c.t.odd = false) (j : ℕ) :
    (fromRow p c).2 0 j = gramPrice p c.t (nodeF c 0) (nodeF c j) := by
  simp only [fromRow,sym]
  rw [reciprocal p c hc (nodeF c j) (nodeF c 0)]
  ring

theorem bilinear (p : Config) (l : ℕ) (a b : ℝ) (u v : Feature) :
    Jet.physical p (couple false l (fun z i => a*u z i) (fun z i => b*v z i)) =
       (a*b) * Jet.physical p (couple false l u v) := by
  rw [← phy_mul]
  congr 1
  funext z
  simp only [couple,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem distribute (p : Config) (l : ℕ) (u : Feature) (n : ℕ)
    (v : ℕ → Feature) (c : ℕ → ℝ) :
    Jet.physical p (couple false l u (mixed n v c)) =
       ∑ i ∈ range n, c i * Jet.physical p (couple false l u (v i)) := by
  simp_rw [← phy_mul]
  rw [← phy_sum]
  congr 1
  funext z
  simp only [couple,mixed,mul_sum]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range n)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.fromSingle
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.distribute
