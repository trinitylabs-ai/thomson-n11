import SharedFaces

/- Edge intervals for joined price proofs. A genuine geometric face must
satisfy both sides of the restriction. No solver or interval premise survives
when the two cases of the real order are joined. -/
namespace Thomson.Graph18.EdgePrice
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13
open Thomson.Graph18.Fixed
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

def Bounds (X : I) (x : ℝ) : Prop :=
  (X.a = left18 ∨ (X.a:ℝ) ≤ x*2^72) ∧
  (X.b = right18 ∨ x*2^72 ≤ (X.b:ℝ))

theorem full (x : ℝ) : Bounds ⟨left18,right18⟩ x :=
  ⟨Or.inl rfl,Or.inl rfl⟩

theorem rim {x : ℝ} (h : x ≤ 22/100) : Bounds ⟨left18,rimHi⟩ x := by
  refine ⟨Or.inl rfl, Or.inr ?_⟩
  norm_num [rimHi]
  linarith only [h]

theorem lower {a b : ℤ} {x : ℝ} (hb : 0 < b) (h : (a:ℝ)/b ≤ x) :
    Bounds ⟨(fract a b).a,right18⟩ x :=
  ⟨Or.inr ((frac_ok hb).1.trans (mul_le_mul_of_nonneg_right h (by positivity))),Or.inl rfl⟩

theorem upper {a b : ℤ} {x : ℝ} (hb : 0 < b) (h : x ≤ (a:ℝ)/b) :
    Bounds ⟨left18,(fract a b).b⟩ x :=
  ⟨Or.inl rfl,Or.inr ((mul_le_mul_of_nonneg_right h (by positivity)).trans (frac_ok hb).2)⟩

theorem axis {x : ℝ} {X : I} (lo : 2*h18-1 ≤ x)
    (hi : x ≤ 5667263/10000000) (c : Bounds X x) : X.ok x := by
  unfold h18 at lo
  constructor
  · rcases c.1 with h|h
    · rw [h]; norm_num [left18]; linarith only [lo]
    · exact h
  · rcases c.2 with h|h
    · rw [h]; norm_num [right18]; linarith only [hi]
    · exact h

private theorem vertex (p : Configuration 11) (i a b : Idx) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) = ang p i a b := by
  unfold θ ang cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

/-- A single checked trace can be applied to any number of physical
triangles, with freely permuted vertex indices and any physical chart. -/
theorem face {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j k : Idx} (e : tri fs i j k) {q : Price} {w : Trace} {a b c : I}
    (he : ev q a b c w = true) (hq : q.rim = false)
    (hx : Bounds a (dot (p j) (p k))) (hy : Bounds b (dot (p i) (p k)))
    (hz : Bounds c (dot (p i) (p j))) :
    (q.need : ℝ) ≤ (q.a:ℝ)*ang p i j k + (q.b:ℝ)*ang p j i k + (q.c:ℝ)*ang p k i j +
      (q.u:ℝ)*dot (p j) (p k) + (q.v:ℝ)*dot (p i) (p k) + (q.w:ℝ)*dot (p i) (p j) := by
  obtain ⟨ij,ik,jk,-⟩ := e.info hp
  obtain ⟨t,ht,hi,hj,hk,-⟩ := e
  obtain ⟨l,hg⟩ := face_bounds hp ht hi hj hk
  have H : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    unfold shifted at hg ⊢
    linear_combination hg
  have h := checked w (p:=q) (X:=a) (Y:=b) (Z:=c)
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

end Thomson.Graph18.EdgePrice
#print axioms Thomson.Graph18.EdgePrice.face
