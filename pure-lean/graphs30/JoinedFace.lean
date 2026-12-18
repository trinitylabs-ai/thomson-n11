import JoinedCheck
namespace Thomson.Graph18.Joined
open Thomson.Graph18.EdgePrice Thomson.Price13.Poly
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13
open Thomson.Graph18.Fixed
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

private theorem vertex (p : Configuration 11) (i a b : Idx) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) = ang p i a b := by
  unfold θ ang cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

/-- A single checked trace can be applied to any number of physical
triangles, with freely permuted vertex indices and any physical chart. -/
theorem face {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j k : Idx} (e : tri fs i j k) {q : Price} {w : Trace} {a b c : I}
    {A B C : Bank} {u v r : P}
    (he : run q a b c A B C w = true) (hq : q.rim = false)
    (va : Bank.valid u a A = true) (vb : Bank.valid v b B = true) (vc : Bank.valid r c C = true)
    (hx : Bounds a (dot (p j) (p k))) (hy : Bounds b (dot (p i) (p k)))
    (hz : Bounds c (dot (p i) (p j))) :
    (q.need : ℝ) ≤ (q.a:ℝ)*ang p i j k + (q.b:ℝ)*ang p j i k + (q.c:ℝ)*ang p k i j +
      (q.u:ℝ)*dot (p j) (p k) + (q.v:ℝ)*dot (p i) (p k) + (q.w:ℝ)*dot (p i) (p j) +
      cutPay u (dot (p j) (p k)) + cutPay v (dot (p i) (p k)) + cutPay r (dot (p i) (p j)) := by
  obtain ⟨ij,ik,jk,-⟩ := e.info hp
  obtain ⟨t,ht,hi,hj,hk,-⟩ := e
  obtain ⟨l,hg⟩ := face_bounds hp ht hi hj hk
  have H : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    unfold shifted at hg ⊢
    linear_combination hg
  have h := run_ok w (q:=q) (X:=a) (Y:=b) (Z:=c)
    (x:=dot (p j) (p k)) (y:=dot (p i) (p k)) (z:=dot (p i) (p j))
    (axis (face_bounds hp ht hj hk hi).1 jk.2 hx)
    (axis (face_bounds hp ht hi hk hj).1 ik.2 hy) (axis l ij.2 hz)
    (by simpa [Price.h,hq] using H) hq va vb vc he
  have hj' := vertex p j i k
  have hk' := vertex p k i j
  rw [dot_comm' (p j) (p i)] at hj'
  rw [dot_comm' (p k) (p j),dot_comm' (p k) (p i)] at hk'
  unfold supports at h
  rw [vertex p i j k,hj',hk'] at h
  exact h

end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.face
