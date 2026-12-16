import Preflight
import FaceRows
import Split97
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable Graph18

theorem allNonedges {g : ℕ} (hg : g ∈ chosen) {x : Configuration 11}
    (hp : physical x ((chart g).faces.map asFace))
    {e : Side} (he : e ∈ (chart g).others) :
    (nonCredit rates e:ℝ) ≤ residual (otherValue rates x e) :=
  nonedge_paid Poly.haveRow hg hp he

theorem from46 (h : ∀ k ∈ Rows.used, Rows.support k) (g : ℕ) (hg : g ∈ chosen) :
    Need g := fun x hp => ⟨Rows.applyRows h g hg x hp⟩

theorem margin46 (h : ∀ k ∈ Rows.used, Rows.support k) (g : ℕ) (hg : g ∈ chosen)
    (x : Configuration 11) (hc : Registered.Cell g x) :
    comparisonU + 5775/10^7 < energy x :=
  price13_if Poly.haveRow g hg (from46 h g hg) x hc

theorem graph44_of_faces19 (h : ∀ k ∈ Rows.used, Rows.support k)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) : GraphObligations degreeSixIds.toFinset :=
  all44_if Poly.haveRow (from46 h) individual small large

open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_of_faces19 (bands : RootCover.ExternalBands)
    (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (h : ∀ k ∈ Rows.used, Rows.support k)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_if Poly.haveRow bands caps ceilings (from46 h) individual small large
end Thomson.Price13
#print axioms Thomson.Graph18.twelve_closed
#print axioms Thomson.Graph18.assemble32
#print axioms Thomson.Price13.Block.price_blocks
#print axioms Thomson.Price13.Block.global_bound
#print axioms Thomson.Price13.Block.star_bound
#print axioms Thomson.Price13.Bend.paid
#print axioms Thomson.Price13.Mid.routingCount
#print axioms Thomson.Price13.Poly.haveRow
#print axioms Thomson.Price13.Rows.form3
#print axioms Thomson.Price13.allNonedges
#print axioms Thomson.Price13.margin46
#print axioms Thomson.Price13.graph44_of_faces19
#print axioms Thomson.Price13.global_of_faces19
#check Thomson.Price13.global_of_faces19
