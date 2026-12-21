import SpanAll725
namespace Thomson.Graph18.Joined.Route725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
structure Request (m : ℕ) where
  b : Bound m
  flip : Bool
  ix : Nat
  iy : Nat
  iz : Nat
structure Chart where
  l : Site → Face → Request 0
  h : Site → Face → Request 1
  c : Angular.Row → Request 2
  d : Angular.Row → Request 2
def mirrorEnds (t u : PFrame.Side) :=
  decide (t.lo.n = u.lo.n ∧ t.lo.d = u.lo.d ∧ t.hi.n = u.hi.n ∧ t.hi.d = u.hi.d)
def atEdge (g : Span725.Group) (ix : Nat) (i j : Site) (s : PFrame.Side) : Bool :=
  match g.uses[ix]? with
  | none => false
  | some v => pairOK v.edge.low i j && mirrorEnds v.edge.side s
def match3 {m : ℕ} (r : Request m) (g : Span725.Group) (i j k : Site) :=
  atEdge g r.ix i j r.b.box.x && atEdge g r.iy i k r.b.box.y && atEdge g r.iz j k r.b.box.z
def valid3 {m : ℕ} (r : Request m) (g : Span725.Group) (i j k : Site) :=
  if r.flip then match3 r g i k j else match3 r g i j k
def validChart (g : Span725.Group) (d : Chart) :=
  mesh725.all (fun f => (List.finRange 11).all fun i =>
    !hasVertex f i || (valid3 (d.l i f) g i (others f i).1 (others f i).2 &&
                         valid3 (d.h i f) g i (others f i).1 (others f i).2)) &&
  rows725.all (fun r => valid3 (d.c r) g r.c r.a r.b && valid3 (d.d r) g r.d r.a r.b)
def attached (g : Span725.Group) := ∃ xs ∈ Span725.batches, g ∈ xs
noncomputable section
def val {m : ℕ} (p : Points) (r : Request m) (i j k : Site) :=
  if r.flip then approx p r.b i k j else approx p r.b i j k
def lowPay (d : Chart) (p : Points) (i : Site) (f : Face) :=
  val p (d.l i f) i (others f i).1 (others f i).2
def highPay (d : Chart) (p : Points) (i : Site) (f : Face) :=
  val p (d.h i f) i (others f i).1 (others f i).2
def crossPay (d : Chart) (p : Points) (r : Angular.Row) :=
  val p (d.c r) r.c r.a r.b + val p (d.d r) r.d r.a r.b
private theorem ends {t u : PFrame.Side} (h : mirrorEnds t u = true) : t = u := by
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases u with ⟨⟨e,f⟩,⟨j,k⟩⟩
  simp only [mirrorEnds,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl
theorem invert {i j k : Site} (h : onFace mesh725 i j k) : onFace mesh725 i k j := by
  obtain ⟨f,hf,hi,hj,hk⟩ := h
  exact ⟨f,hf,hi,hk,hj⟩
theorem flipCos (p : Points) (i j k : Site) : cosGap p i k j = cosGap p i j k := by
  unfold cosGap
  rw [Thomson.dot_comm (p k) (p j)]
  ring_nf
theorem flipChord (p : Points) (i j k : Site) : gamma p k j i = gamma p j k i := by
  unfold gamma chordCos
  rw [Thomson.dot_comm (p k) (p j)]
  ring_nf
private theorem corners {i j k : Site} (h : carries i j k = true) : onFace mesh725 i j k := by
  simpa only [carries,List.any_eq_true,decide_eq_true_eq,onFace] using h
private theorem vertices : mesh725.all (fun f => (List.finRange 11).all fun i =>
    !hasVertex f i || carries i (others f i).1 (others f i).2) = true := by decide +kernel
private theorem edges : rows725.all (fun r =>
    carries r.c r.a r.b && carries r.d r.a r.b) = true := by decide +kernel

variable {g : Span725.Group} {p : Points} (hg : attached g) (hp : physical p Face725)
    (hd : Supports p (Input725.source g.k).domain)
include hg hp hd
theorem place {s : PFrame.Side} {i j : Site} {a : ℕ} (h : atEdge g a i j s = true) :
    s.has (dot (p i) (p j)) := by
  unfold atEdge at h
  split at h
  · contradiction
  · rename_i v he
    obtain ⟨xs,hx,hv⟩ := hg
    obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp h
    have h0 := Span725.registered hp xs hx g hv hd v (List.mem_of_getElem? he)
    rw [dot_ok p e,ends t] at h0
    exact h0
theorem in3 {m : ℕ} {r : Request m} {i j k : Site} (h : match3 r g i j k = true) :
    inside p r.b i j k := by
  simp only [match3,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  exact ⟨place hg hp hd a,place hg hp hd b,place hg hp hd c⟩
theorem bottom_ok {r : Request 0} {i j k : Site} (f : onFace mesh725 i j k)
    (h : valid3 r g i j k = true) : val p r i j k ≤ arccos (cosGap p i j k) := by
  unfold valid3 at h
  unfold val
  by_cases e : r.flip = true <;> simp only [e,if_true,if_false] at h ⊢
  · rw [←flipCos p i j k];exact lo hp (invert f) _ (in3 hg hp hd h)
  · exact lo hp f _ (in3 hg hp hd h)
theorem top_ok {r : Request 1} {i j k : Site} (f : onFace mesh725 i j k)
    (h : valid3 r g i j k = true) : arccos (cosGap p i j k) ≤ val p r i j k := by
  unfold valid3 at h
  unfold val
  by_cases e : r.flip = true <;> simp only [e,if_true,if_false] at h ⊢
  · rw [←flipCos p i j k];exact hi hp (invert f) _ (in3 hg hp hd h)
  · exact hi hp f _ (in3 hg hp hd h)
theorem chord_ok {r : Request 2} {i j k : Site} (f : onFace mesh725 i j k)
    (h : valid3 r g i j k = true) : val p r i j k ≤ gamma p j k i := by
  unfold valid3 at h
  unfold val
  by_cases e : r.flip = true <;> simp only [e,if_true,if_false] at h ⊢
  · rw [←flipChord p i j k];exact ch hp (invert f) _ (in3 hg hp hd h)
  · exact ch hp f _ (in3 hg hp hd h)
theorem covers {d : Chart} (h : validChart g d = true) :
    Covers p mesh725 rows725 (lowPay d p) (highPay d p) (crossPay d p) := by
  have hs : ∀ i, ∀ f ∈ mesh725, hasVertex f i = true →
      onFace mesh725 i (others f i).1 (others f i).2 := by
    intro i f hf hv
    have t := List.all_eq_true.mp (List.all_eq_true.mp vertices f hf) i (by simp)
    apply corners
    simpa only [hv,Bool.not_true,Bool.false_or] using t
  unfold validChart at h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,?_,?_⟩
  · intro i f hf h0
    have v := List.all_eq_true.mp (List.all_eq_true.mp ha f hf) i (by simp)
    simp only [h0,Bool.not_true,Bool.false_or,Bool.and_eq_true] at v
    exact bottom_ok hg hp hd (hs i f hf h0) v.1
  · intro i f hf h0
    have v := List.all_eq_true.mp (List.all_eq_true.mp ha f hf) i (by simp)
    simp only [h0,Bool.not_true,Bool.false_or,Bool.and_eq_true] at v
    exact top_ok hg hp hd (hs i f hf h0) v.2
  · intro j hj
    have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges j hj)
    have r := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hb j hj)
    exact add_le_add (chord_ok hg hp hd (corners t.1) r.1) (chord_ok hg hp hd (corners t.2) r.2)
theorem charge {d : Chart} (h : validChart g d = true)
    {l u : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hu : ∀ i, 0 ≤ u i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit mesh725 rows725 (lowPay d p) (highPay d p) (crossPay d p) l u nu :=
  packet725 hp (covers hg hp hd h) hl hu hn
end
end Thomson.Graph18.Joined.Route725
#print axioms Thomson.Graph18.Joined.Route725.covers
#print axioms Thomson.Graph18.Joined.Route725.charge
