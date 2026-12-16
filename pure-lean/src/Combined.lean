import Fan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Signed Delaunay angle rows for an edge in a physical hull. -/
namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

private theorem cosA (f d : ℝ) (hd : 0 < d) :
    cos (arctan (f/d)) = d / √(d^2+f^2) ∧
    sin (arctan (f/d)) = f / √(d^2+f^2) := by
  have t : √(1+(f/d)^2) = √(d^2+f^2) / d := by
    rw [show 1+(f/d)^2 = (d^2+f^2)/d^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  rw [cos_arctan,sin_arctan,t]
  constructor <;> field_simp

theorem atan_sign {a b : ℝ} (h : 0 ≤ a+b) : 0 ≤ arctan a + arctan b := by
  have t : -arctan a ≤ arctan b := by
    rw [← arctan_neg,arctan_le_arctan_iff]
    linarith only [h]
  linarith only [t]

theorem corner_phi {x y z d : ℝ}
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2) (hz : 0 < 1-z)
    (hd : 0 < d) (g : d^2 = 1+2*x*y*z-x^2-y^2-z^2) :
    arccos ((z-x*y) / (√(1-x^2) * √(1-y^2))) =
      arctan ((1+x-y-z)/d) + arctan ((1+y-x-z)/d) := by
  let f := 1+x-y-z
  let k := 1+y-x-z
  have lo : 0 ≤ arctan (f/d) + arctan (k/d) := by
    apply atan_sign
    rw [←add_div]
    exact div_nonneg (by unfold f k; linarith only [hz]) hd.le
  have hi : arctan (f/d) + arctan (k/d) ≤ π := by
    linarith only [arctan_lt_pi_div_two (f/d), arctan_lt_pi_div_two (k/d)]
  have e1 : d^2-f*k = 2*(1-z)*(z-x*y) := by rw [g];unfold f k;ring
  have e2 : √(d^2+f^2)*√(d^2+k^2) =
      2*(1-z)*(√(1-x^2)*√(1-y^2)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      mul_pow,mul_pow (√(1-x^2)),Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,g]
    unfold f k;ring
  have co : cos (arctan (f/d) + arctan (k/d)) =
      (z-x*y)/(√(1-x^2)*√(1-y^2)) := by
    rw [cos_add,(cosA f d hd).1,(cosA k d hd).1,(cosA f d hd).2,(cosA k d hd).2,
      div_mul_div_comm,div_mul_div_comm,←sub_div,←sq,e1,e2,mul_div_mul_left _ _ (by positivity)]
  rw [←co,Real.arccos_cos lo hi]

def phi (p : Configuration 11) (a b c : Idx) :=
  arctan ((1+dot (p a) (p b)-dot (p a) (p c)-dot (p b) (p c)) /
    |det3 (p a) (p b) (p c)|)

theorem phi_comm (p : Configuration 11) (a b c : Idx) : phi p a b c = phi p b a c := by
  unfold phi
  rw [dot_comm' (p b) (p a),show det3 (p b) (p a) (p c) = -det3 (p a) (p b) (p c) by
    unfold det3;ring,abs_neg]
  congr 2;ring

theorem det_sq (P Q R : Dir)
    (hP : dot P P = 1) (hQ : dot Q Q = 1) (hR : dot R R = 1) :
    |det3 P Q R|^2 = 1+2*dot P Q*dot P R*dot Q R-(dot P Q)^2-(dot P R)^2-(dot Q R)^2 := by
  rw [sq_abs]
  calc
    _ = dot P P*dot Q Q*dot R R + 2*dot P Q*dot P R*dot Q R -
      (dot P Q)^2*dot R R - (dot P R)^2*dot Q Q - (dot Q R)^2*dot P P := by
      simp only [det3,dot,Fin.sum_univ_three]
      ring
    _ = _ := by rw [hP,hQ,hR];ring

variable {p : Configuration 11} {fs : List Face} {a b c d : Idx}

theorem corner (hs : OnUnitSphere p) (ab : Near p a b) (ac : Near p a c) (bc : Near p b c)
    (nz : det3 (p a) (p b) (p c) ≠ 0) :
    ang p a b c = phi p a b c + phi p a c b := by
  unfold ang cosGap phi
  rw [dot_comm' (p c) (p b),show det3 (p a) (p c) (p b) = -det3 (p a) (p b) (p c) by
    unfold det3;ring,abs_neg]
  exact corner_phi (by nlinarith only [ab.1,ab.2]) (by nlinarith only [ac.1,ac.2])
    (by linarith only [bc.2]) (abs_pos.mpr nz)
    (det_sq _ _ _ (unit_dot hs a) (unit_dot hs b) (unit_dot hs c))

theorem opposite (hs : OnUnitSphere p) (ab : Near p a b) (ac : Near p a c) (bc : Near p b c)
    (nz : det3 (p a) (p b) (p c) ≠ 0) :
    ang p a b c + ang p b a c - ang p c a b = 2*phi p a b c := by
  have z₁ : det3 (p b) (p a) (p c) ≠ 0 := by
    rw [show det3 (p b) (p a) (p c) = -det3 (p a) (p b) (p c) by unfold det3;ring]
    exact neg_ne_zero.mpr nz
  have z₂ : det3 (p c) (p a) (p b) ≠ 0 := by
    rw [show det3 (p c) (p a) (p b) = det3 (p a) (p b) (p c) by unfold det3;ring]
    exact nz
  rw [corner hs ab ac bc nz,corner hs ab.rev bc ac z₁,corner hs ac.rev bc.rev ab z₂,
    phi_comm p b a c,phi_comm p c a b,phi_comm p c b a]
  ring

end
end Thomson.G260
#print axioms Thomson.G260.opposite

namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

/- Rescale two common interior coordinates simultaneously. The normalizer
   and rotated coordinates reproduce Turn18's convention. -/
private theorem normalized (z n : Dir) (h : 0 < dot n z) :
    ∃ d : ℝ, 0 < d ∧ dot (fun k => d * z k) (fun k => d * z k) = 1 := by
  have hz : 0 < dot z z := by
    have hd : dot z z = ∑ k, (z k)^2 := by simp [dot,pow_two]
    by_contra! hh
    have hz0 : ∀ k, z k = 0 := by
      intro k
      have l : (z k)^2 ≤ ∑ j, (z j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [← hd] at l
      exact sq_eq_zero_iff.mp (le_antisymm (l.trans hh) (sq_nonneg _))
    simp [dot,hz0] at h
  have ht := Real.sqrt_pos.mpr hz
  refine ⟨1 / √(dot z z),by positivity,?_⟩
  calc
    _ = (1 / √(dot z z))^2 * dot z z := by
      generalize 1 / √(dot z z) = t
      simp only [dot,Fin.sum_univ_three]; ring
    _ = 1 := by rw [div_pow, Real.sq_sqrt hz.le]; field_simp

private theorem turn_cone {p : Configuration 11} {i a b : Fin 11} {f : Face}
    (rot : Rot f i a b) (z : Dir) (w s t : ℝ) (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (eq : ∀ k, z k = w * p i k + s * p a k + t * p b k) : cone p f z true := by
  rcases rot with rfl | rfl | rfl
  · exact ⟨w,s,t,⟨hw,hs,ht⟩,eq⟩
  · exact ⟨t,w,s,⟨ht,hw,hs⟩,fun k => by dsimp only;rw [eq k];ring⟩
  · exact ⟨s,t,w,⟨hs,ht,hw⟩,fun k => by dsimp only;rw [eq k];ring⟩


private theorem expansion (A B C D : Dir) (h : det3 A B C ≠ 0) :
    ∃ x y t : ℝ, det3 A B D = t*det3 A B C ∧
      ∀ k, D k = x*A k + y*B k + t*C k := by
  refine ⟨det3 D B C / det3 A B C, det3 A D C / det3 A B C,
    det3 A B D / det3 A B C, (div_mul_cancel₀ _ h).symm, ?_⟩
  intro k
  field_simp
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl|rfl|rfl <;> unfold det3 <;> ring

variable {p : Configuration 11} {fs : List Face} {f g : Face} {a b c d : Idx}

/-- Strict interior disjointness forces the third sites onto opposite sides
of the radial plane of their common edge. No general position is used. -/
private theorem through (hp : physical p fs) (hf : f ∈ fs) (hg : g ∈ fs) (ne : f ≠ g)
    (r : Rot f a b c) (s : Rot g a b d) {x y t : ℝ}
    (e : ∀ k, p d k = x*p a k + y*p b k + t*p c k) : t ≤ 0 := by
  by_contra! ht
  let u := 1+|x|
  let v := 1+|y|
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hx : 0 < u+x := by unfold u; linarith only [neg_le_abs x]
  have hy : 0 < v+y := by unfold v; linarith only [neg_le_abs y]
  let z := fun k => u*p a k + v*p b k + p d k
  obtain ⟨n,_,h,nb,nd,-⟩ := support_rot s (hp.2.2.1 g hg)
  have hz : dot n z = u*dot n (p a) + v*dot n (p b) + dot n (p d) := by
    simp only [dot,z,Fin.sum_univ_three]
    ring
  rw [nb,nd] at hz
  obtain ⟨q,hq,un⟩ := normalized z n (by rw [hz]; positivity)
  apply ne
  apply hp.2.2.2.2.1 _ un f hf g hg
  · refine turn_cone r _ (q*(u+x)) (q*(v+y)) (q*t)
        (mul_pos hq hx) (mul_pos hq hy) (mul_pos hq ht) (fun k => ?_)
    dsimp only [z]
    rw [e k];ring
  · exact turn_cone s _ (q*u) (q*v) q (by positivity) (by positivity) hq
      (fun k => by dsimp only [z];ring)

private theorem rad (hp : physical p fs) (hf : f ∈ fs) (r : Rot f a b c)
    (dist : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) :
    Near p a b ∧ Near p a c ∧ Near p b c ∧ det3 (p a) (p b) (p c) ≠ 0 := by
  obtain ⟨hab,hac,hbc⟩ := rot_distinct r dist
  have h : tri fs a b c := by
    refine ⟨f,hf,?_,?_,?_,hab,hac,hbc⟩ <;> rcases r with rfl|rfl|rfl <;> simp
  obtain ⟨ab,ac,bc,-⟩ := h.info hp
  obtain ⟨n,hn,h0,nb,nc,-⟩ := support_rot r (hp.2.2.1 f hf)
  exact ⟨ab,ac,bc,det3_ne_zero _ _ _ n (unit_dot hp.1 a) (unit_dot hp.1 b)
    (unit_dot hp.1 c) hn h0 nb nc (by linarith only [ab.2]) (by linarith only [ac.2])
    (by linarith only [bc.2])⟩


def edgeSum (p : Configuration 11) (a b c : Idx) : ℝ :=
  ang p a b c + ang p b a c - ang p c a b

/-- The only inequality used is support at D for the first face ABC.
D lies on the far side of the radial AB plane by disjointness, even if
all four sites lie on one circle. -/
theorem signedEdge (hp : physical p fs) (hf : f ∈ fs) (hg : g ∈ fs)
    (ne : f ≠ g) (r : Rot f a b c) (s : Rot g a b d)
    (fdis : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2)
    (gdis : g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2) :
    0 ≤ edgeSum p a b c + edgeSum p a b d := by
  obtain ⟨ab,ac,bc,hc⟩ := rad hp hf r fdis
  obtain ⟨-,ad,bd,hd⟩ := rad hp hg s gdis
  obtain ⟨x,y,t,vol,e⟩ := expansion _ _ _ (p d) hc
  have ht := through hp hf hg ne r s e
  obtain ⟨n,hn,h,nb,nc,hub⟩ := support_rot r (hp.2.2.1 f hf)
  have lin (q : Dir) : dot q (p d) =
      x*dot q (p a) + y*dot q (p b) + t*dot q (p c) := by
    simp only [dot,Fin.sum_univ_three,e];ring
  have bound : x+y+t ≤ 1 := by
    have lt := hub d
    rw [lin,nb,nc] at lt
    apply le_of_mul_le_mul_right _ h
    linarith only [lt]
  have ht' : t < 0 := lt_of_le_of_ne ht (fun h0 => hd (by rw [vol,h0,zero_mul]))
  have g : 0 ≤ phi p a b c + phi p a b d := by
    unfold phi
    rw [vol,abs_mul,abs_of_neg ht',lin (p a),lin (p b),unit_dot hp.1,unit_dot hp.1,
      dot_comm' (p b) (p a)]
    apply atan_sign
    rw [div_mul_eq_div_div,←add_div]
    refine div_nonneg ?_ (abs_nonneg _)
    rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ (neg_pos.mpr ht')]
    have pos : 0 ≤ 1 + dot (p a) (p b) := by linarith only [ab.1]
    linear_combination (1+dot (p a) (p b)) * bound
  unfold edgeSum
  rw [opposite hp.1 ab ac bc hc,opposite hp.1 ab ad bd hd]
  linarith only [g]

end
end Thomson.G260
#print axioms Thomson.G260.signedEdge
