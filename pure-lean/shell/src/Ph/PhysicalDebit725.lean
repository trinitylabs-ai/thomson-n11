import PhysicalAngle725
namespace Thomson.Graph18.Joined.PhysicalAngle725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
noncomputable section
abbrev mesh725 := Archived725.mesh
def carries (i j k : Site) : Bool :=
  mesh725.any fun f => decide (Corner f i ∧ Corner f j ∧ Corner f k)
private theorem corners {i j k : Site} (h : carries i j k = true) : onFace mesh725 i j k := by
  simpa only [carries,List.any_eq_true,decide_eq_true_eq,onFace] using h
private theorem vertices : mesh725.all (fun f => (List.finRange 11).all fun i =>
    !hasVertex f i || carries i (others f i).1 (others f i).2) = true := by decide +kernel
private theorem edges : rows725.all (fun r =>
    carries r.c r.a r.b && carries r.d r.a r.b) = true := by decide +kernel
structure Bundle where
  below : Site → Face → Bound 0
  above : Site → Face → Bound 1
  first : Angular.Row → Bound 2
  second : Angular.Row → Bound 2
namespace Bundle
variable (b : Bundle) {p : Points}
def low (p : Points) (i : Site) (f : Face) := approx p (b.below i f) i (others f i).1 (others f i).2
def high (p : Points) (i : Site) (f : Face) := approx p (b.above i f) i (others f i).1 (others f i).2
def across (p : Points) (r : Angular.Row) := approx p (b.first r) r.c r.a r.b + approx p (b.second r) r.d r.a r.b
def fitsBox (p : Points) :=
  (∀ i, ∀ f ∈ mesh725, hasVertex f i = true →
    inside p (b.below i f) i (others f i).1 (others f i).2 ∧
    inside p (b.above i f) i (others f i).1 (others f i).2) ∧
  (∀ r ∈ rows725, inside p (b.first r) r.c r.a r.b ∧ inside p (b.second r) r.d r.a r.b)
theorem covers (hp : physical p mesh725) (h : b.fitsBox p) :
    Covers p mesh725 rows725 (b.low p) (b.high p) (b.across p) := by
  have site : ∀ i, ∀ f ∈ mesh725, hasVertex f i = true →
      onFace mesh725 i (others f i).1 (others f i).2 := by
    intro i f hf hv
    have t := List.all_eq_true.mp (List.all_eq_true.mp vertices f hf) i (by simp)
    apply corners
    simpa only [hv,Bool.not_true,Bool.false_or] using t
  refine ⟨?_,?_,?_⟩
  · intro i f hf hi0
    exact lo hp (site i f hf hi0) _ (h.1 i f hf hi0).1
  · intro i f hf hi0
    exact hi hp (site i f hf hi0) _ (h.1 i f hf hi0).2
  · intro j hj
    have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges j hj)
    exact add_le_add (ch hp (corners t.1) _ (h.2 j hj).1) (ch hp (corners t.2) _ (h.2 j hj).2)
theorem charge (hp : physical p mesh725) (h : b.fitsBox p)
    {l u : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit mesh725 rows725 (b.low p) (b.high p) (b.across p) l u nu :=
  packet725 hp (b.covers hp h) hl hu hn
end Bundle
end
end Thomson.Graph18.Joined.PhysicalAngle725
#print axioms Thomson.Graph18.Joined.PhysicalAngle725.Bundle.covers
#print axioms Thomson.Graph18.Joined.PhysicalAngle725.Bundle.charge
