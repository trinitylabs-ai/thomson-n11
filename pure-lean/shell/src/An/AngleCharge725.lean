import AngleCube725
import AngularData725

/- The two spherical approximants have opposite signs in the pencil.
   The third line is a lower bound for the Euclidean chord angle.
   Each signed error enters once, before multiplication by the dual weight. -/
namespace Thomson.Graph18.Joined.Envelope725
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option Elab.async true
noncomputable section

def alpha (p : Points) (i : Site) (f : Face) : ℝ :=
  arccos (cosGap p i (others f i).1 (others f i).2)

def total (mesh : List Face) (i : Site) (a : Site → Face → ℝ) :=
  ((mesh.filter (fun f => hasVertex f i)).map (a i)).sum

structure Covers (p : Points) (mesh : List Face) (edges : List Angular.Row)
    (low high : Site → Face → ℝ) (across : Angular.Row → ℝ) : Prop where
  low_le : ∀ i, ∀ f ∈ mesh, hasVertex f i = true → low i f ≤ alpha p i f
  le_high : ∀ i, ∀ f ∈ mesh, hasVertex f i = true → alpha p i f ≤ high i f
  opposite : ∀ j ∈ edges,
    across j ≤ gamma p j.a j.b j.c + gamma p j.a j.b j.d

def debit (mesh : List Face) (edges : List Angular.Row)
    (low high : Site → Face → ℝ) (across : Angular.Row → ℝ)
    (lo hi : Site → ℝ) (nu : Angular.Row → ℝ) : ℝ :=
  (∑ i, (lo i * (total mesh i high - 2*π) + hi i * (2*π - total mesh i low))) +
    (edges.map fun r => nu r * (π - across r)).sum

private theorem sum_le {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ i ∈ xs, f i ≤ g i) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem total_ok {p : Points} {mesh : List Face} {edges : List Angular.Row}
    {low high : Site → Face → ℝ} {across : Angular.Row → ℝ}
    (hs : sound mesh edges p) (cov : Covers p mesh edges low high across)
    (i : Site) : total mesh i low ≤ 2*π ∧ 2*π ≤ total mesh i high := by
  have h := hs.1 i
  change total mesh i (alpha p) = 2*π at h
  rw [←h]
  constructor
  · apply sum_le
    intro f hf
    obtain ⟨hm,hi⟩ := List.mem_filter.mp hf
    exact cov.low_le i f hm hi
  · apply sum_le
    intro f hf
    obtain ⟨hm,hi⟩ := List.mem_filter.mp hf
    exact cov.le_high i f hm hi

theorem debit_ok {p : Points} {mesh : List Face} {edges : List Angular.Row}
    {low high : Site → Face → ℝ} {across : Angular.Row → ℝ}
    (hs : sound mesh edges p) (cov : Covers p mesh edges low high across)
    {lo hi : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ lo i)
    (hh : ∀ i, 0 ≤ hi i) (hn : ∀ r ∈ edges, 0 ≤ nu r) :
    0 ≤ debit mesh edges low high across lo hi nu := by
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    obtain ⟨a,b⟩ := total_ok hs cov i
    exact add_nonneg (mul_nonneg (hl i) (sub_nonneg.mpr b))
      (mul_nonneg (hh i) (sub_nonneg.mpr a))
  · apply List.sum_nonneg
    intro v hv
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hv
    rw [←e]
    exact mul_nonneg (hn j hj) (sub_nonneg.mpr ((cov.opposite j hj).trans (hs.2 j hj)))

theorem packet725 {p : Points} (hp : physical p Archived725.mesh)
    {low high : Site → Face → ℝ} {across : Angular.Row → ℝ}
    (cov : Covers p Archived725.mesh rows725 low high across)
    {lo hi : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ lo i)
    (hh : ∀ i, 0 ≤ hi i) (hn : ∀ r ∈ rows725, 0 ≤ nu r) :
    0 ≤ debit Archived725.mesh rows725 low high across lo hi nu :=
  debit_ok (certified725 hp) cov hl hh hn

theorem packet1155 {p : Points} (hp : physical p Archived1155.mesh)
    {low high : Site → Face → ℝ} {across : Angular.Row → ℝ}
    (cov : Covers p Archived1155.mesh rows1155 low high across)
    {lo hi : Site → ℝ} {nu : Angular.Row → ℝ} (hl : ∀ i, 0 ≤ lo i)
    (hh : ∀ i, 0 ≤ hi i) (hn : ∀ r ∈ rows1155, 0 ≤ nu r) :
    0 ≤ debit Archived1155.mesh rows1155 low high across lo hi nu :=
  debit_ok (certified1155 hp) cov hl hh hn

end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.packet725
#print axioms Thomson.Graph18.Joined.Envelope725.packet1155

