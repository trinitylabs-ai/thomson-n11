import Link18

/-! Shared, graph-independent adapters. For an ordinary triangle, a shifted
Gram bound is inferred from the actual supporting face. A reduced interval
is allowed only with an explicit dot bound for that very edge. No trivalent
vertex, topology, solver value or floating point margin is taken on trust. -/
namespace Thomson.Graph18.SharedFaces
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13
open Thomson.Graph18.Fixed
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

def ceiling (u : ℤ) (v : ℝ) : Prop := u = right18 ∨ (u = rimHi ∧ v ≤ 22/100)

private theorem axis {x : ℝ} {u : ℤ} (lo : 2*h18-1 ≤ x)
    (hi : x ≤ 5667263/10000000) (c : ceiling u x) : Inside left18 u x := by
  unfold h18 at lo
  rcases c with rfl | ⟨rfl,h⟩
  · norm_num [Inside,left18,right18]
    constructor <;> linarith only [lo,hi]
  · norm_num [Inside,left18,rimHi]
    constructor <;> linarith only [lo,h]

private theorem vertex (p : Configuration 11) (i a b : Idx) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) = ang p i a b := by
  unfold θ ang cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

/-- A single checked trace can be applied to any number of physical
triangles, with freely permuted vertex indices and any physical chart. -/
theorem face {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j k : Idx} (e : tri fs i j k) {q : Price} {w : Trace} {a b c : ℤ}
    (he : ev q ⟨left18,a⟩ ⟨left18,b⟩ ⟨left18,c⟩ w = true) (hq : q.rim = false)
    (hx : ceiling a (dot (p j) (p k))) (hy : ceiling b (dot (p i) (p k)))
    (hz : ceiling c (dot (p i) (p j))) :
    (q.need : ℝ) ≤ (q.a:ℝ)*ang p i j k + (q.b:ℝ)*ang p j i k + (q.c:ℝ)*ang p k i j +
      (q.u:ℝ)*dot (p j) (p k) + (q.v:ℝ)*dot (p i) (p k) + (q.w:ℝ)*dot (p i) (p j) := by
  obtain ⟨ij,ik,jk,-⟩ := e.info hp
  obtain ⟨t,ht,hi,hj,hk,-⟩ := e
  obtain ⟨l,hg⟩ := face_bounds hp ht hi hj hk
  have H : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    unfold shifted at hg ⊢
    linear_combination hg
  have h := checked w (p:=q) (X:=⟨left18,a⟩) (Y:=⟨left18,b⟩) (Z:=⟨left18,c⟩)
    (x:=dot (p j) (p k)) (y:=dot (p i) (p k)) (z:=dot (p i) (p j))
    (axis (face_bounds hp ht hj hk hi).1 jk.2 hx)
    (axis (face_bounds hp ht hi hk hj).1 ik.2 hy) (axis l ij.2 hz)
    (by simpa [Price.ok,Price.h,hq] using H) he
  have hj' := vertex p j i k
  have hk' := vertex p k i j
  rw [dot_comm' (p j) (p i)] at hj'
  rw [dot_comm' (p k) (p j),dot_comm' (p k) (p i)] at hk'
  unfold Price.claim at h
  rw [vertex p i j k,hj',hk'] at h
  exact h

/-- Registration bridge shared by every chosen graph. -/
theorem by_geometry {g : ℕ} (hg : g ∈ chosen) {fs : List Face}
    (hfs : (chart g).faces.map asFace = fs)
    (no : ∀ p : Configuration 11, physical p fs → False)
    (p : Configuration 11) (hc : Registered.Cell g p) : False := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [←registration g hg t ht,hfs] at hp
  exact no (p ∘ σ) hp

/-- A graph with no geometric obstruction can reuse the common dual.
Only the distinct rows of this graph are required. -/
def localRows (g : ℕ) : Finset ℕ := ((chart g).faces.map Triangle.kind).toFinset

theorem by_rows {g : ℕ} (hg : g ∈ chosen) (h : ∀ k ∈ localRows g, Rows.support k)
    (x : Configuration 11) (hc : Registered.Cell g x) :
    comparisonU + 5775/10^7 < energy x := by
  apply price13_if Poly.haveRow g hg _ x hc
  intro p hp
  constructor
  intro f hf
  rw [Rows.form3 p hp.1 g hg f hf]
  exact h f.kind (List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩)) _ _ _
    ⟨g,hg,f,hf,rfl,p,hp,rfl,rfl,rfl⟩
end Thomson.Graph18.SharedFaces
#print axioms Thomson.Graph18.SharedFaces.face
#print axioms Thomson.Graph18.SharedFaces.by_geometry
#print axioms Thomson.Graph18.SharedFaces.by_rows
