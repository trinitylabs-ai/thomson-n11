import GraphStarAccounting
import GraphStarNatural
import C725Bill

namespace Thomson.Radix.Fan.C725Pay
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6 Pay725
open Thomson.Graph18.Joined.CorridorQ.Physical725.Star
open Thomson.DelaunayHandoff ThreePhysicalGraphs
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 39000
set_option Elab.async false
theorem transfer_cost (p : Config) (hp : OnUnitSphere p) (e : Edge) :
    charge p original ≤ price (DX p e) kernel := by
  have h := sheetPrice hp e Stage725.linked Trace725.bound Trace725.traced len
    (by decide : 17 ≤ 20) sparse checked bill factor
  exact (keepNatural hp Stage725.linked original [C725.t39, C725.t40, C725.t41, C725.t42, C725.t43, C725.t44, C725.t45, C725.t46, C725.t47, C725.t48, C725.t49, C725.t50, C725.t51, C725.t52] rfl).trans_eq h

open Thomson.Graph18.Joined.CorridorQ.Physical725
theorem cold_available {p : Configuration 11} (hp : ThreePhysicalGraphs.physical p Thomson.Graph18.Joined.CorridorQ.Face725) (e : Edge)
    {q : ℝ} (hpays : baseline + price (DX p e) kernel ≤ energy p - q)
    {r : ExactSoc.Record} (hr : r ∈ ExactSoc.rows) :
    ∃ c : Cold r p, c.base = baseline ∧ c.polynomials = q ∧
        single r (energy p - c.polynomials) c.base c.K = rawPrice p r q :=
  original_serve hp ((add_le_add (le_refl baseline) (transfer_cost p hp.1 e)).trans hpays) hr
end
end Thomson.Radix.Fan.C725Pay
#print axioms Thomson.Radix.Fan.C725Pay.transfer_cost
#print axioms Thomson.Radix.Fan.C725Pay.cold_available
