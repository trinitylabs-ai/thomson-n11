import Deg78.Angle78

/-!
One-turn lemma for physical entries, with no cyclic labelling hypothesis.
A ray far enough along a site and offset by a fixed tangent vector can only
meet incident triangles.  Their closed tangent arcs thus cover a full turn.
The open arcs are pairwise disjoint by the physical uniqueness hypothesis.
-/
namespace Thomson.Turn18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.AngleArc Thomson.Sectors Real Set MeasureTheory

noncomputable section

private theorem cap_lt {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j : Fin 11} (h : i ≠ j) : dot (p i) (p j) ≤ 3/5 := by
  have cap := hp.2.2.2.2.2.1
  rcases lt_or_gt_of_ne h with h|h
  · linarith only [cap i j h]
  · rw [dot_comm']; linarith only [cap j i h]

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

private theorem incident {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (i : Fin 11) (v : Dir) (hv : dot (p i) v = 0) :
    ∃ f ∈ (fs.filter (fun g => hasVertex g i)).toFinset, ∃ L d : ℝ, 0 < d ∧
      cone p f (fun k => d * (L * p i k + v k)) false := by
  let L := 10 * (1 + dot v v)
  have hL : 0 < L := by simp [L,dot,Fin.sum_univ_three,←sq]; positivity
  let z := fun k => L * p i k + v k
  have mix (n : Dir) : dot n z = L * dot n (p i) + dot n v := by
    simp only [dot,Fin.sum_univ_three,z]; ring
  have hi : dot (p i) z = L := by rw [mix,unit_dot hp.1,hv];ring
  obtain ⟨d,hd,hu⟩ := normalized z (p i) (hi.symm ▸ hL : 0 < dot (p i) z)
  obtain ⟨f,hf,hcone⟩ := hp.2.2.2.1 _ hu
  refine ⟨f,?_,L,d,hd,hcone⟩
  rw [List.mem_toFinset,List.mem_filter]
  refine ⟨hf,?_⟩
  simp only [hasVertex, Bool.or_eq_true, beq_iff_eq]
  by_contra! h
  obtain ⟨n,hn,hh,hb,hc,hub⟩ := hp.2.2.1 f hf
  obtain ⟨r,hr,hr'⟩ := hp.2.2.2.2.2.2
  have half := (DegreeHigh.half_lt_cos hr.1 (by linarith : r < 60)).trans_le
    (DegreeHigh.height_ge hr hn hub)
  obtain ⟨a,b,c,habc,e⟩ := hcone
  obtain ⟨ha,hb0,hc0⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := habc
  have hm (w : Dir) : d * dot w z =
      a * dot w (p f.1) + b * dot w (p f.2.1) + c * dot w (p f.2.2) := by
    calc
      _ = dot w (fun k => d * z k) := by simp only [dot,Fin.sum_univ_three];ring
      _ = _ := by simp only [dot,Fin.sum_univ_three,e];ring
  have hi' := hm (p i)
  rw [hi] at hi'
  have lo : d * L ≤ (a+b+c) * (3/5) := by
    linarith only [hi',mul_le_mul_of_nonneg_left (cap_lt hp h.1.1.symm) ha,
      mul_le_mul_of_nonneg_left (cap_lt hp h.1.2.symm) hb0,
      mul_le_mul_of_nonneg_left (cap_lt hp h.2.symm) hc0]
  have nv : dot n v ≤ L/20 := by
    have hsq : 0 ≤ ∑ k, (n k - v k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [L,dot,Fin.sum_univ_three] at hn hsq ⊢
    linarith only [hn,hsq]
  have zn : dot n z ≤ L * dot n (p f.1) + L/20 := by
    rw [mix]; exact add_le_add (mul_le_mul_of_nonneg_left (hub i) hL.le) nv
  have e' := hm n
  rw [hb,hc] at e'
  have zd := mul_le_mul_of_nonneg_left zn hd.le
  have hiM : 3/2 * (d * L) ≤ a+b+c := by linarith only [lo,mul_pos hd hL]
  have M := mul_le_mul_of_nonneg_right hiM hh.le
  linarith only [zd,e',M,mul_lt_mul_of_pos_left half (mul_pos hd hL),mul_pos hd hL]


private theorem turn_cone {p : Configuration 11} {i a b : Fin 11} {f : Face}
    (rot : Rot f i a b) (z : Dir) (w s t : ℝ) (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (eq : ∀ k, z k = w * p i k + s * p a k + t * p b k) : cone p f z true := by
  rcases rot with rfl | rfl | rfl
  · exact ⟨w,s,t,⟨hw,hs,ht⟩,eq⟩
  · exact ⟨t,w,s,⟨ht,hw,hs⟩,fun k => by dsimp only;rw [eq k];ring⟩
  · exact ⟨s,t,w,⟨hs,ht,hw⟩,fun k => by dsimp only;rw [eq k];ring⟩

private theorem projected_disjoint {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i A : Fin 11} (hρ : 0 < 1 - dot (p i) (p A) ^ 2)
    {g h : Face} (hg : g ∈ fs) (hh : h ∈ fs) {a b a' b' : Fin 11}
    (hrg : Rot g i a b) (hrh : Rot h i a' b') {s t s' t' : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hs0' : 0 < s') (ht0' : 0 < t')
    (hX : s * Xc p i A a + t * Xc p i A b = s' * Xc p i A a' + t' * Xc p i A b')
    (hY : s * Yc p i A a + t * Yc p i A b = s' * Yc p i A a' + t' * Yc p i A b') : g = h := by
  let v := fun k => s * p a k + t * p b k - s' * p a' k - t' * p b' k
  have lin (e : Dir) : dot v e = s * dot (p a) e + t * dot (p b) e - s' * dot (p a') e -
      t' * dot (p b') e := by simp only [v,dot,Fin.sum_univ_three]; ring
  have h1 : dot v (e1 (p i) (p A)) = 0 := by rw [lin];unfold Xc at hX;linarith
  have h2 : dot v (e2 (p i) (p A)) = 0 := by rw [lin];unfold Yc at hY;linarith
  have hv := eq_of_frame_zero (p i) (p A) v (unit_dot hp.1 i) (unit_dot hp.1 A) hρ h1 h2
  let w := 1 + |dot v (p i)|
  have hw : 0 < w := by unfold w; positivity
  have hw' : 0 < w + dot v (p i) := by unfold w;linarith [neg_le_abs (dot v (p i))]
  let z := fun k => w * p i k + s * p a k + t * p b k
  obtain ⟨n,_,hσ,ha,hb,-⟩ := support_rot hrg (hp.2.2.1 g hg)
  have hz : dot n z = (w+s+t) * dot n (p i) := by
    calc
      _ = w * dot n (p i) + s * dot n (p a) + t * dot n (p b) := by
        simp only [z,dot,Fin.sum_univ_three];ring
      _ = _ := by rw [ha,hb];ring
  obtain ⟨d,hd,hu⟩ := normalized z n (by rw [hz]; positivity)
  refine hp.2.2.2.2.1 _ hu g hg h hh ?_ ?_
  · exact turn_cone hrg _ (d*w) (d*s) (d*t) (by positivity) (by positivity)
      (by positivity) (fun k => by simp only [z]; ring)
  · refine turn_cone hrh _ (d*(w+dot v (p i))) (d*s') (d*t') (mul_pos hd hw') (by positivity)
      (by positivity) (fun k => ?_)
    have e := hv k
    change s * p a k + t * p b k - s' * p a' k - t' * p b' k = dot v (p i) * p i k at e
    dsimp only [z]
    linear_combination d * e


private theorem frame_inverse (P A : Dir) (hp : dot P P = 1) (ha : dot A A = 1)
    (x y : ℝ) :
    ∃ v : Dir, dot P v = 0 ∧ dot v (e1 P A) = (1 - dot P A ^ 2) * x ∧
      dot v (e2 P A) = (1 - dot P A ^ 2) * y := by
  let u := e1 P A
  let w := e2 P A
  let v := fun k => x * u k + y * w k
  have lin (e : Dir) : dot v e = x * dot u e + y * dot w e := by
    simp only [v,dot,Fin.sum_univ_three];ring
  have hu : dot u u = 1 - dot P A ^ 2 := by
    simp only [u,e1,dot,Fin.sum_univ_three] at hp ha ⊢
    linear_combination ha + (P 0*A 0 + P 1*A 1 + P 2*A 2)^2 * hp
  have hw : dot w w = 1 - dot P A ^ 2 := by
    calc
      _ = dot P P * dot A A - dot P A ^ 2 := by simp only [w,e2,dot,Fin.sum_univ_three];ring
      _ = _ := by rw [hp,ha,one_mul]
  have huw : dot u w = 0 := by simp only [u,w,e1,e2,dot,Fin.sum_univ_three];ring
  refine ⟨v,?_,?_,?_⟩
  · rw [dot_comm',lin,dot_comm' u P,dot_comm' w P,frame_e1_P P A hp,frame_e2_P];ring
  · change dot v u = _
    rw [lin,hu,dot_comm' w u,huw];ring
  · change dot v w = _
    rw [lin,huw,hw];ring

private theorem closed_rot {p : Configuration 11} {f : Face} {i a b : Fin 11}
    (rot : Rot f i a b) {z : Dir} (h : cone p f z false) :
    ∃ w s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ∀ k, z k = w * p i k + s * p a k + t * p b k := by
  obtain ⟨u,v,r,e,eq⟩ := h
  obtain ⟨hu,hv,hr⟩ : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r := e
  rcases rot with rfl | rfl | rfl
  · exact ⟨u,v,r,hv,hr,eq⟩
  · exact ⟨v,r,u,hr,hu,fun k => by rw [eq k];dsimp only;ring⟩
  · exact ⟨r,u,v,hu,hv,fun k => by rw [eq k];dsimp only;ring⟩

private theorem planar_cover {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i A : Fin 11} (hρ : 0 < 1 - dot (p i) (p A) ^ 2) (x y : ℝ) :
    ∃ g ∈ (fs.filter (fun f => hasVertex f i)).toFinset, ∃ s t : ℝ,
      0 ≤ s ∧ 0 ≤ t ∧
      x = s * (orientC p i A g).1 + t * (orientC p i A g).2.2.1 ∧
      y = s * (orientC p i A g).2.1 + t * (orientC p i A g).2.2.2 := by
  obtain ⟨v,hv,e₁,e₂⟩ := frame_inverse (p i) (p A) (unit_dot hp.1 i) (unit_dot hp.1 A) x y
  obtain ⟨g,hg,L,d,hd,hcone⟩ := incident hp i v hv
  have hr : Rot g i (others g i).1 (others g i).2 := by
    apply rot_others
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hg)).2
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at h
    tauto
  let a := (others g i).1
  let b := (others g i).2
  obtain ⟨w,s,t,hs,ht,e⟩ := closed_rot hr hcone
  let H := d * (1 - dot (p i) (p A) ^ 2)
  have hH : 0 < H := mul_pos hd hρ
  have formula (q : Dir) (r : ℝ) (h : dot (p i) q = 0)
      (hq : dot v q = (1 - dot (p i) (p A)^2) * r) :
      r = s / H * dot (p a) q + t / H * dot (p b) q := by
    have eq : d * (L * dot (p i) q + dot v q) =
        w * dot (p i) q + s * dot (p a) q + t * dot (p b) q := by
      calc
        _ = dot (fun k => d * (L * p i k + v k)) q := by simp only [dot,Fin.sum_univ_three]; ring
        _ = _ := by simp only [dot,Fin.sum_univ_three,e,a,b]; ring
    rw [h,hq] at eq
    field_simp
    unfold H
    linarith only [eq]
  have ex := formula _ _ (frame_e1_P (p i) (p A) (unit_dot hp.1 i)) e₁
  have ey := formula _ _ (frame_e2_P (p i) (p A)) e₂
  refine ⟨g,hg,?_⟩
  unfold orientC
  split_ifs
  · exact ⟨s/H,t/H,div_nonneg hs hH.le,div_nonneg ht hH.le,ex,ey⟩
  · exact ⟨t/H,s/H,div_nonneg ht hH.le,div_nonneg hs hH.le,
      ex.trans (add_comm _ _),ey.trans (add_comm _ _)⟩


/-- In a non-wrapping oriented sector, nonnegative planar coefficients
force membership in the associated closed argument interval. The formulae
for the endpoint directions use the trigonometry of Angle78.vec_arc. -/
private theorem closed_argument (α₀ u1 u2 w1 w2 : ℝ) (hx : 0 < u1 * w2 - u2 * w1)
    (fit : startAngle α₀ u1 u2 + gapAngle u1 u2 w1 w2 ≤ α₀ + 2 * π)
    {t s r : ℝ} (ht : t ∈ Ioo α₀ (α₀ + 2 * π))
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ex : Real.cos t = s*u1+r*w1) (ey : Real.sin t = s*u2+r*w2) :
    t ∈ Icc (startAngle α₀ u1 u2) (startAngle α₀ u1 u2 + gapAngle u1 u2 w1 w2) := by
  have lag : (u1 * w1 + u2 * w2) ^ 2 + (u1 * w2 - u2 * w1) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring
  have hprod : 0 < (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by nlinarith [sq_nonneg (u1 * w1 + u2 * w2)]
  have hu : 0 < u1 ^ 2 + u2 ^ 2 := by
    by_contra h0'; have h := not_lt.mp h0'
    have h0 : u1 ^ 2 + u2 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hw : 0 < w1 ^ 2 + w2 ^ 2 := by
    by_contra h0'; have h := not_lt.mp h0'
    have h0 : w1 ^ 2 + w2 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, mul_zero] at hprod; exact lt_irrefl _ hprod
  set ru := √(u1 ^ 2 + u2 ^ 2) with hru
  set rw' := √(w1 ^ 2 + w2 ^ 2) with hrw
  have hru0 : 0 < ru := Real.sqrt_pos.mpr hu
  have hrw0 : 0 < rw' := Real.sqrt_pos.mpr hw
  have hru2 : ru ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt hu.le
  have hrw2 : rw' ^ 2 = w1 ^ 2 + w2 ^ 2 := Real.sq_sqrt hw.le
  set c := (u1 * w1 + u2 * w2) / (ru * rw') with hc
  have hone : 1 - c ^ 2 = ((u1 * w2 - u2 * w1) / (ru * rw')) ^ 2 := by
    rw [hc, div_pow, div_pow, mul_pow, hru2, hrw2]
    field_simp
    linear_combination -lag
  have hc2 : c ^ 2 < 1 := by
    have : 0 < ((u1 * w2 - u2 * w1) / (ru * rw')) ^ 2 := by positivity
    linarith
  have hcabs : |c| < 1 := (sq_lt_one_iff_abs_lt_one c).mp hc2
  have hcl : -1 < c := (abs_lt.mp hcabs).1
  have hcr : c < 1 := (abs_lt.mp hcabs).2
  have hγdef : gapAngle u1 u2 w1 w2 = Real.arccos c := rfl
  have hcosγ : Real.cos (gapAngle u1 u2 w1 w2) = c := by
    rw [hγdef]; exact Real.cos_arccos hcl.le hcr.le
  have hsinγ : Real.sin (gapAngle u1 u2 w1 w2) = (u1 * w2 - u2 * w1) / (ru * rw') := by
    rw [hγdef, Real.sin_arccos, hone]
    exact Real.sqrt_sq (by positivity)
  have hγ0 : 0 < gapAngle u1 u2 w1 w2 := by rw [hγdef]; exact Real.arccos_pos.mpr hcr
  have hγπ : gapAngle u1 u2 w1 w2 < π := by rw [hγdef]; exact Real.arccos_lt_pi.mpr hcl
  -- the start angle
  have hz : (⟨u1, u2⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at hu; norm_num at hu
  have hnorm : ‖(⟨u1, u2⟩ : ℂ)‖ = ru := by
    rw [Complex.norm_def, Complex.normSq_mk, hru]; congr 1; ring
  set θ := startAngle α₀ u1 u2 with hθ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ = Complex.arg ⟨u1, u2⟩ - n * (2 * π) :=
    ⟨toIcoDiv Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩), by
      rw [hθ, startAngle]
      linarith [self_sub_toIcoMod_eq_mul Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩)]⟩
  have hcosθ : Real.cos θ = u1 / ru := by
    rw [hn, Real.cos_sub_int_mul_two_pi, Complex.cos_arg hz, hnorm]
  have hsinθ : Real.sin θ = u2 / ru := by
    rw [hn, Real.sin_sub_int_mul_two_pi, Complex.sin_arg, hnorm]
  have hθmem : θ ∈ Ico α₀ (α₀ + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos α₀ _
  -- the end direction
  have hn1 : u1 * (u1 * w1 + u2 * w2) - u2 * (u1 * w2 - u2 * w1) = w1 * ru ^ 2 := by
    rw [hru2]; ring
  have hn2 : u2 * (u1 * w1 + u2 * w2) + u1 * (u1 * w2 - u2 * w1) = w2 * ru ^ 2 := by
    rw [hru2]; ring
  have hcosend : Real.cos (θ + gapAngle u1 u2 w1 w2) = w1 / rw' := by
    rw [Real.cos_add, hcosθ, hsinθ, hcosγ, hsinγ, hc]
    have e : u1 / ru * ((u1 * w1 + u2 * w2) / (ru * rw')) -
        u2 / ru * ((u1 * w2 - u2 * w1) / (ru * rw')) =
        (u1 * (u1 * w1 + u2 * w2) - u2 * (u1 * w2 - u2 * w1)) / (ru ^ 2 * rw') := by
      field_simp
    rw [e, hn1]
    field_simp
  have hsinend : Real.sin (θ + gapAngle u1 u2 w1 w2) = w2 / rw' := by
    rw [Real.sin_add, hcosθ, hsinθ, hcosγ, hsinγ, hc]
    have e : u2 / ru * ((u1 * w1 + u2 * w2) / (ru * rw')) +
        u1 / ru * ((u1 * w2 - u2 * w1) / (ru * rw')) =
        (u2 * (u1 * w1 + u2 * w2) + u1 * (u1 * w2 - u2 * w1)) / (ru ^ 2 * rw') := by
      field_simp
    rw [e, hn2]
    field_simp
  have hsin1 : 0 ≤ Real.sin (t - θ) := by
    rw [Real.sin_sub,ex,ey,hcosθ,hsinθ]
    convert div_nonneg (mul_nonneg hr hx.le) hru0.le using 1
    ring
  have hsin2 : 0 ≤ Real.sin (θ + gapAngle u1 u2 w1 w2 - t) := by
    rw [Real.sin_sub,ex,ey,hcosend,hsinend]
    convert div_nonneg (mul_nonneg hs hx.le) hrw0.le using 1
    ring
  have restrict (d : ℝ) (h : π < d) (h' : d < 2 * π) : Real.sin d < 0 := by
    rw [← Real.sin_sub_two_pi d]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  change θ + gapAngle u1 u2 w1 w2 ≤ _ at fit
  constructor
  · change θ ≤ t
    by_contra! hl
    by_cases h' : -π < t - θ
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h').not_ge hsin1
    · exact (restrict _ (by linarith) (by linarith [ht.1])).not_ge hsin2
  · change t ≤ θ + gapAngle u1 u2 w1 w2
    by_contra! hl
    by_cases h' : -π < θ + gapAngle u1 u2 w1 w2 - t
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h').not_ge hsin2
    · exact (restrict _ (by linarith) (by linarith [ht.2,hθmem.1])).not_ge hsin1


/-- Extending Angle78.arcs_sum_le: its no-wrap argument applies to the chosen start,
then the reverse inequality comes from the cover by closed intervals. -/
private theorem arcs_sum_full {ι β : Type*} (S : Finset ι) (d : ℝ → β) (hd : ∀ t, d (t + 2 * π) = d t)
    (C : ι → Set β) (α γ : ι → ℝ) (f₀ : ι) (hf₀ : f₀ ∈ S)
    (hα : ∀ g ∈ S, α f₀ ≤ α g ∧ α g < α f₀ + 2 * π)
    (hγ : ∀ g ∈ S, 0 < γ g ∧ γ g ≤ 2 * π)
    (harc : ∀ g ∈ S, ∀ t ∈ Ioo (α g) (α g + γ g), d t ∈ C g)
    (hdisj : ∀ g ∈ S, ∀ h ∈ S, g ≠ h → Disjoint (C g) (C h))
    (cover : (∀ g ∈ S, α g + γ g ≤ α f₀ + 2 * π) →
      ∀ t ∈ Ioo (α f₀) (α f₀ + 2 * π), ∃ g ∈ S, t ∈ Icc (α g) (α g + γ g)) :
    ∑ g ∈ S, γ g = 2 * π := by
  have fit : ∀ g ∈ S, α g + γ g ≤ α f₀ + 2 * π := by
    intro g hg
    by_cases hgf : g = f₀
    · subst hgf; linarith [(hγ g hg).2]
    by_contra H0
    have H := not_le.mp H0
    set m := min (γ f₀) (α g + γ g - (α f₀ + 2 * π)) with hm
    have hm0 : 0 < m := lt_min (hγ f₀ hf₀).1 (by linarith)
    have hm1 : m ≤ γ f₀ := min_le_left _ _
    have hm2 : m ≤ α g + γ g - (α f₀ + 2 * π) := min_le_right _ _
    set t := α f₀ + 2 * π + m / 2 with htdef
    have ht1 : t ∈ Ioo (α g) (α g + γ g) := ⟨by linarith [(hα g hg).2], by linarith⟩
    have ht2 : t - 2 * π ∈ Ioo (α f₀) (α f₀ + γ f₀) := ⟨by linarith, by linarith⟩
    have e : d t = d (t - 2 * π) := by rw [← hd (t - 2 * π), sub_add_cancel]
    exact Set.disjoint_left.mp (hdisj g hg f₀ hf₀ hgf) (harc g hg t ht1)
      (e ▸ harc f₀ hf₀ _ ht2)
  refine le_antisymm (arcs_sum_le S d hd C α γ f₀ hf₀ hα hγ harc hdisj) ?_
  have sub : Ioo (α f₀) (α f₀ + 2 * π) ⊆ ⋃ g ∈ S, Icc (α g) (α g + γ g) := by
    intro t ht
    obtain ⟨g,hg,htg⟩ := cover fit t ht
    exact mem_iUnion₂.mpr ⟨g,hg,htg⟩
  have hle : volume (Ioo (α f₀) (α f₀ + 2 * π)) ≤
      ∑ g ∈ S, volume (Icc (α g) (α g + γ g)) :=
    (measure_mono sub).trans (measure_biUnion_finset_le S _)
  simp only [Real.volume_Ioo,Real.volume_Icc,add_sub_cancel_left] at hle
  have hnonneg (g) (hg : g ∈ S) : 0 ≤ γ g := (hγ g hg).1.le
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hnonneg)).mp hle


/-- Physical angle equality. The frame and orientation convention is that of
`Sectors.angle_sum_le`, with strict disjointness transported directly from closed-mesh data. -/
theorem angle_sum_eq {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      Real.arccos (cosGap p i (others g i).1 (others g i).2) = 2 * π := by
  have hs := hp.1
  have hlt (j k : Fin 11) (h : j ≠ k) : dot (p j) (p k) < 1 :=
    lt_of_le_of_lt (cap_lt hp h) (by norm_num)
  set T := (fs.filter (fun g => hasVertex g i)).toFinset with hT
  have memT : ∀ g ∈ T, g ∈ fs ∧ Rot g i (others g i).1 (others g i).2 := by
    intro g hg
    rw [hT, List.mem_toFinset, List.mem_filter] at hg
    refine ⟨hg.1, rot_others g i ?_⟩
    have h2 := hg.2
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at h2
    tauto
  obtain ⟨f₀,hf₀,-⟩ := incident hp i 0 (by simp [dot])
  obtain ⟨hf₀fs, hr₀⟩ := memT f₀ hf₀
  have hdist₀ := rot_distinct hr₀ (hcorner f₀ hf₀fs)
  obtain ⟨n₀, hn₀, hσ₀, ha₀, -, -⟩ := support_rot hr₀ (hp.2.2.1 f₀ hf₀fs)
  set A := (others f₀ i).1 with hAdef
  have hlow : -1 < dot (p i) (p A) := by
    have h := Thomson.DegreeHigh.plane_pair_dot hs hn₀ (rfl : dot n₀ (p i) = dot n₀ (p i)) ha₀
    nlinarith [pow_pos hσ₀ 2]
  have hup : dot (p i) (p A) < 1 := hlt i A hdist₀.1
  have hρ : 0 < 1 - dot (p i) (p A) ^ 2 := by nlinarith
  have hcross : ∀ g ∈ T, crossC p i A g ≠ 0 := by
    intro g hg
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hia, hib, hab⟩ := rot_distinct hrg (hcorner g hgfs)
    obtain ⟨n, hn, hσ, hna, hnb, -⟩ := support_rot hrg (hp.2.2.1 g hgfs)
    have hdet := det3_ne_zero (p i) (p (others g i).1) (p (others g i).2) n (unit_dot hs i)
      (unit_dot hs _) (unit_dot hs _) hn hσ hna hnb (hlt _ _ hia) (hlt _ _ hib) (hlt _ _ hab)
    have hfc := frame_cross (p i) (p A) (p (others g i).1) (p (others g i).2) (unit_dot hs i)
      (unit_dot hs A)
    unfold crossC Xc Yc
    rw [hfc]
    exact mul_ne_zero hρ.ne' hdet
  set α₀ := Complex.arg ⟨(orientC p i A f₀).1, (orientC p i A f₀).2.1⟩ with hα₀
  have hst : startAngle α₀ (orientC p i A f₀).1 (orientC p i A f₀).2.1 = α₀ := by
    unfold startAngle
    rw [← hα₀]
    exact toIcoMod_eq_self Real.two_pi_pos |>.mpr ⟨le_refl _, by linarith [Real.two_pi_pos]⟩
  have key := arcs_sum_full T (fun t => (Real.cos t, Real.sin t))
    (fun t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]) (coneC p i A)
    (fun g => startAngle α₀ (orientC p i A g).1 (orientC p i A g).2.1)
    (fun g => gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
      (orientC p i A g).2.2.2) f₀ hf₀ ?_ ?_ ?_ ?_ ?_
  · calc ∑ g ∈ T, Real.arccos (cosGap p i (others g i).1 (others g i).2)
        = ∑ g ∈ T, gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
            (orientC p i A g).2.2.2 :=
          Finset.sum_congr rfl (fun g _ => (orient_gap hs i A g hρ).symm)
      _ = 2 * π := key
  · intro g hg
    have hmem := (vec_arc α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))).2.2.1
    dsimp only
    rw [hst]
    exact ⟨hmem.1, hmem.2⟩
  · intro g hg
    have hv := vec_arc α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))
    exact ⟨hv.1, by linarith [hv.2.1, Real.pi_pos]⟩
  · intro g hg t ht
    exact orient_arc p i A g (hcross g hg) α₀ t ht
  · intro g hg h hh hne
    rw [Set.disjoint_left]
    rintro z ⟨s, t, hs0, ht0, hz1, hz2⟩ ⟨s', t', hs0', ht0', hz1', hz2'⟩
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hhfs, hrh⟩ := memT h hh
    exact hne (projected_disjoint hp hρ hgfs hhfs hrg hrh hs0 ht0 hs0' ht0'
      (hz1.symm.trans hz1') (hz2.symm.trans hz2'))
  · intro fit t ht
    obtain ⟨g,hg,s,r,hs0,hr0,ex,ey⟩ := planar_cover hp hρ (Real.cos t) (Real.sin t)
    have hf := fit g hg
    dsimp only at ht hf
    rw [hst] at ht hf
    exact ⟨g,hg,closed_argument α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))
      hf ht hs0 hr0 ex ey⟩

theorem angle_sum_list {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2)
    (nd : fs.Nodup) (i : Fin 11) :
    ((fs.filter (fun g => hasVertex g i)).map (fun g =>
      Real.arccos (cosGap p i (others g i).1 (others g i).2))).sum = 2 * π := by
  rw [← List.sum_toFinset _ (nd.filter _)]
  exact angle_sum_eq hp hcorner i

#print axioms angle_sum_eq
#print axioms angle_sum_list

end
end Thomson.Turn18
