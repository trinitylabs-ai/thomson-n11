import Combined
namespace Thomson.G260.Twin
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
    (r : Rot f a b c) (s : Rot g b a d) {x y t : ℝ}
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
  · exact turn_cone s _ (q*v) (q*u) q (by positivity) (by positivity) hq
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


/-- The only inequality used is support at D for the first face ABC.
D lies on the far side of the radial AB plane by disjointness, even if
all four sites lie on one circle. -/
theorem signedFlip (hp : physical p fs) (hf : f ∈ fs) (hg : g ∈ fs)
    (ne : f ≠ g) (r : Rot f a b c) (s : Rot g b a d)
    (fdis : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2)
    (gdis : g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2) :
    0 ≤ edgeSum p a b c + edgeSum p a b d := by
  obtain ⟨ab,ac,bc,hc⟩ := rad hp hf r fdis
  obtain ⟨-,bd,ad,hd0⟩ := rad hp hg s gdis
  have hd : det3 (p a) (p b) (p d) ≠ 0 := by
    rw [show det3 (p a) (p b) (p d) = -det3 (p b) (p a) (p d) by unfold det3; ring]
    exact neg_ne_zero.mpr hd0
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
end Thomson.G260.Twin
#print axioms Thomson.G260.Twin.signedFlip
