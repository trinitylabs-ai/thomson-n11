import PricePartition
import PriceTurns

/-! Exact target for the analytic part of the 13 registered e113 cells.
All five fields refer to the very same point configuration and chart.
Membership, reindexing, pair accounting, transfers and angle sums are
handled in the proof rather than imposed as hypotheses. -/
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs

structure Five (g : ℕ) (x : Configuration 11) : Prop where
  face : ∀ f ∈ (chart g).faces,
    (faceCredit rates f : ℝ) ≤ residual (faceValue rates (chart g) x f)
  nonedge : ∀ e ∈ (chart g).others,
    (nonCredit rates e : ℝ) ≤ residual (otherValue rates x e)
  alongEdges : 0 ≤ combined (chart g) (evaluate rates (chart g) x) Entry.bend
  globalKernel : -(fullCost rates (chart g) : ℝ) ≤
    combined (chart g) (evaluate rates (chart g) x) Entry.legendre
  starKernel : -(starCost rates (chart g) : ℝ) ≤
    combined (chart g) (evaluate rates (chart g) x) Entry.spoke

def Required (g : ℕ) : Prop :=
  ∀ x : Configuration 11, physical x ((chart g).faces.map asFace) → Five g x

theorem evidence_five (g : ℕ) (hg : g ∈ chosen) (x : Configuration 11)
    (hp : physical x ((chart g).faces.map asFace)) (h : Five g x) :
    Evidence rates (chart g) (evaluate rates (chart g) x) (energy x) where
  face := h.face
  nonedge := h.nonedge
  partition := partition_all g hg x
  fullTurn := Turns.full_turn g hg x hp
  alongEdges := h.alongEdges
  transfers := transfers_all g hg x
  globalKernel := h.globalKernel
  starKernel := h.starKernel

theorem analytic_five (g : ℕ) (hg : g ∈ chosen) (h : Required g) :
    Analytic rates (chart g) :=
  fun x hp => evidence_five g hg x hp (h x hp)

theorem energy_five (g : ℕ) (hg : g ∈ chosen) (h : Required g)
    (x : Configuration 11) (cell : Registered.Cell g x) :
    comparisonU + margin < energy x :=
  energy_if g hg (analytic_five g hg h) x cell

theorem exclude_five (g : ℕ) (hg : g ∈ chosen) (h : Required g)
    (x : Configuration 11) (cell : Registered.Cell g x) (hx : Competitive x) : False :=
  exclude_if g hg (analytic_five g hg h) x hx cell

theorem graph_five (h : ∀ g ∈ chosen, Required g) :
    Thomson.Graph18.GraphObligations chosen.toFinset := by
  intro g hg x hx _outside cell
  have hid : g ∈ chosen := List.mem_toFinset.mp hg
  exact exclude_five g hid (h g hid) x cell hx

end Thomson.Price13

#print axioms Thomson.Price13.evidence_five
#print axioms Thomson.Price13.energy_five
#print axioms Thomson.Price13.exclude_five
#print axioms Thomson.Price13.graph_five
