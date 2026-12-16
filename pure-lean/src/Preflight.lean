import Both
import BendTable
import Twin
import Hook32
import FinishPoly
namespace Thomson.Price13.Bend
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Sectors Thomson.G260
open Thomson.Price13.Block
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500
noncomputable section
variable {x : Configuration 11} {fs : List Face}
theorem comm (x : Configuration 11) (a b c : Fin 11) : edgeSum x b a c = edgeSum x a b c := by
  unfold edgeSum
  rw [ang_comm x c b a,add_comm]
theorem joint (hp : physical x fs) {f g : Face} {a b c d : Fin 11}
    (hf : f ∈ fs) (hg : g ∈ fs) (h : f ≠ g) (df : den f) (dg : den g)
    (r : cyclic f a b c) (s : cyclic g a b d) :
    0 ≤ edgeSum x a b c + edgeSum x a b d := by
  rcases r with r|r <;> rcases s with s|s
  · exact signedEdge hp hf hg h r s df dg
  · exact Twin.signedFlip hp hf hg h r s df dg
  · rw [←comm x a b c,←comm x a b d]
    exact Twin.signedFlip hp hf hg h r s df dg
  · rw [←comm x a b c,←comm x a b d]
    exact signedEdge hp hf hg h r s df dg

def tax (x : Configuration 11) (u : Corner) : ℝ :=
  10^20 * ((rates.edges.getD u.2.2 default).beta:ℝ) *
    edgeSum x (node u.1.1) (node u.1.2) (node u.2.1)
theorem hinge (hp : physical x fs) {h : Hinges} (hl : legal fs h) :
    0 ≤ weigh (pieces h) (tax x) := by
  obtain ⟨hb,hf,hg,ne,df,dg,r,s⟩ := hl
  have cost : 0 ≤ (10:ℝ)^20 * ((rates.edges.getD h.2.1 default).beta:ℝ) :=
    mul_nonneg (by positivity) (by exact_mod_cast hb)
  simp only [weigh,pieces,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero,tax,←mul_add]
  exact mul_nonneg cost (joint hp hf hg ne df dg r s)
theorem gamma_eq (x : Configuration 11) (i j k : ℕ) :
    gamma x i j k = ang x (node i) (node j) (node k) := by
  simp only [gamma,ang,xy,cosGap,mul_comm]

theorem via (x : Configuration 11) (m : Chart) (i j k c : ℕ) :
    (edgeValue rates m x i j k c).bend = tax x (key j k,i,c) := by
  have h : edgeSum x (node (key j k).1) (node (key j k).2) (node i) =
      edgeSum x (node j) (node k) (node i) := by
    rcases le_total j k with hj|hk
    · simp [key,min_eq_left hj,max_eq_right hj]
    · simp only [key,min_eq_right hk,max_eq_left hk]
      exact comm _ _ _ _
  simp only [tax,edgeValue,gamma_eq]
  rw [h,edgeSum]
  rw [ang_comm x (node k) (node i) (node j)]
  ring
theorem one (x : Configuration 11) (m : Chart) (f : Triangle) :
    ((evaluate rates m x).face f).bend = weigh (three f) (tax x) := by
  simp only [evaluate,faceValue,addThree,via,three,weigh,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,add_assoc]
theorem paid (g : ℕ) (hg : g ∈ chosen) (hp : physical x ((chart g).faces.map asFace)) :
    0 ≤ combined (chart g) (evaluate rates (chart g) x) Entry.bend := by
  obtain ⟨hperm,hall⟩ := aligned_all g hg
  have eq : weigh ((chart g).faces.flatMap three) (tax x) =
      weigh (((chart g).edges.map (each (chart g))).flatMap pieces) (tax x) :=
    ((List.isPerm_iff.mp hperm).map _).sum_eq
  have z : total (chart g).others (evaluate rates (chart g) x).other Entry.bend = 0 := by
    simp [total,evaluate,otherValue]
  rw [combined,z,add_zero]
  change 0 ≤ weigh (chart g).faces (fun f => ((evaluate rates (chart g) x).face f).bend)
  simp only [one]
  rw [←flat_w,eq,flat_w,w_eq]
  exact Finset.sum_nonneg fun i _ => hinge hp (hall _ (List.get_mem _ _))
end
end Thomson.Price13.Bend
#print axioms Thomson.Price13.Bend.paid

namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18
set_option maxHeartbeats 1200000

structure Local (g : ℕ) (x : Configuration 11) : Prop where
  face : ∀ f ∈ (chart g).faces,
    (faceCredit rates f : ℝ) ≤ residual (faceValue rates (chart g) x f)
  nonedge : ∀ e ∈ (chart g).others,
    (nonCredit rates e : ℝ) ≤ residual (otherValue rates x e)

def Supports (g : ℕ) : Prop :=
  ∀ x, physical x ((chart g).faces.map asFace) → Local g x

theorem local_five (g : ℕ) (hg : g ∈ chosen) (x : Configuration 11)
    (hp : physical x ((chart g).faces.map asFace)) (h : Local g x) : Five g x where
  face := h.face
  nonedge := h.nonedge
  alongEdges := Bend.paid g hg hp
  globalKernel := Block.global_bound g hg hp.1
  starKernel := Block.star_bound g hg hp.1

theorem local_graphs (h : ∀ g ∈ chosen, Supports g) : GraphObligations chosen.toFinset :=
  graph_five (fun g hg x hp => local_five g hg x hp (h g hg x hp))

theorem reduced (h : ∀ g ∈ chosen, Supports g)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) : GraphObligations degreeSixIds.toFinset :=
  assemble (fun g hg x hp => local_five g hg x hp (h g hg x hp)) individual small large
end Thomson.Price13

#print axioms Thomson.Graph18.twelve_closed
#print axioms Thomson.Graph18.assemble32
#print axioms Thomson.Price13.Block.price_blocks
#print axioms Thomson.Price13.Block.match_all
#print axioms Thomson.Price13.Block.global_bound
#print axioms Thomson.Price13.Block.star_bound
#print axioms Thomson.Price13.Bend.aligned_all
#print axioms Thomson.Price13.Bend.paid
#print axioms Thomson.Price13.local_five
#print axioms Thomson.Price13.local_graphs
#print axioms Thomson.Price13.reduced

/-! Intrinsic 12-case impossibility result and a reduced interface for
the 13 common-price cases. Remaining analytic obligations are explicit. -/
namespace Thomson.Price13
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable Graph18
open Real
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- Only the continuous face supports remain in the 13-price argument. -/
structure Remaining (g : ℕ) (x : Configuration 11) : Prop where
  face : ∀ f ∈ (chart g).faces,
    (faceCredit rates f : ℝ) ≤ residual (faceValue rates (chart g) x f)

def Need (g : ℕ) : Prop := ∀ x, physical x ((chart g).faces.map asFace) → Remaining g x

variable (tab : ∀ i < 97, ∃ w, Poly.valid i w = true)
include tab

theorem nonedge_paid {g : ℕ} (hg : g ∈ chosen) {x : Configuration 11}
    (hp : physical x ((chart g).faces.map asFace))
    {e : Side} (he : e ∈ (chart g).others) :
    (nonCredit rates e:ℝ) ≤ residual (otherValue rates x e) :=
  by
    obtain ⟨w,hw⟩ := tab e.kind (codeBound g hg e he)
    exact nonedge_wide hg hp he hw

theorem remaining_support (g : ℕ) (hg : g ∈ chosen) (h : Need g) : Supports g := by
  intro x hp
  have a := h x hp
  exact ⟨a.face,fun e he => nonedge_paid tab hg hp he⟩

theorem price13_if (g : ℕ) (hg : g ∈ chosen) (h : Need g) (x : Configuration 11)
    (hc : Registered.Cell g x) : comparisonU + 5775/10^7 < energy x :=
  energy_five g hg (fun y hy => local_five g hg y hy (remaining_support tab g hg h y hy)) x hc

theorem all44_if (h : ∀ g ∈ chosen, Need g)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) : GraphObligations degreeSixIds.toFinset :=
  reduced (fun g hg => remaining_support tab g hg (h g hg)) individual small large
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel in
theorem global_if (bands : RootCover.ExternalBands)
    (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (h : ∀ g ∈ chosen, Need g)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) := by
  apply Assembly.global_if32 bands caps ceilings
  intro g hg
  exact all44_if tab h individual small large g (Finset.mem_sdiff.mp hg).1
end Thomson.Price13

#print axioms Thomson.Graph18.twelve_closed
#print axioms Thomson.Graph18.counts
#print axioms Thomson.Graph18.assemble32
#print axioms Thomson.Price13.Block.price_blocks
#print axioms Thomson.Price13.Block.global_bound
#print axioms Thomson.Price13.Block.star_bound
#print axioms Thomson.Price13.Bend.paid
#print axioms Thomson.Price13.incidence_count

#print axioms Thomson.Price13.Poly.wider
#print axioms Thomson.Price13.Mid.apart
#print axioms Thomson.Price13.Mid.via_rims
#print axioms Thomson.Price13.Mid.routingCount
#print axioms Thomson.Price13.nonedge_paid
#print axioms Thomson.Price13.price13_if
#print axioms Thomson.Price13.all44_if

#print axioms Thomson.DelaunayHandoff.Assembly.inputs32
#print axioms Thomson.DelaunayHandoff.Assembly.global_if32
#print axioms Thomson.Price13.global_if
#check Thomson.Price13.global_if
