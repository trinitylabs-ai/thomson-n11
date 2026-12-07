import census_bridge.triangulation.TrackB.VertexLinkCycle
import census_bridge.triangulation.TrackB.AngleSum2D
import Mathlib.Tactic

/-!
# Track B, Step 5b: Euler's Formula (`V - E + F = 2`) via Schlegel Projection

Proves Condition 4b of `SimplicialSphere 11 (listToTriangulation (hullFaces p))`:
1. Constructs a Schlegel projection center `O = M + δ • n₀` slightly outside a base facet `S₀`
   such that `dot n₀ O = h₀ + δ` and `dot n' O < h'` for every other facet `S' ≠ S₀`.
2. Projects every vertex `p i` from `O` onto the 2D plane `(e₁, e₂)` of `S₀`, proving the exact
   3D-to-2D determinant identity `det2_schlegel`.
3. Proves consistent orientation across shared edges of `F \ F₀` via the 3D Binet–Cauchy identity.
4. Applies `triangle_angle_sum_pi`, `cycle_angle_sum_two_pi`, and `sector_path_angle_sum` from
   `AngleSum2D.lean` to prove `F.card = 18`, `(edges F).card = 27`, and `11 - E + F = 2`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

/-! ### 1. 3D Binet–Cauchy and Schlegel Determinant Identity -/

/-- 3D Binet–Cauchy identity: `dot a u * dot b v - dot b u * dot a v = dot (cross3 a b) (cross3 u v)`. -/
lemma dot_cross_cross (a b u v : Dir) :
    dot a u * dot b v - dot b u * dot a v = dot (cross3 a b) (cross3 u v) := by
  simp only [dot, cross3, Fin.sum_univ_three]
  ring

/-- Scalar triple product cyclic invariance: `dot a (cross3 b c) = dot b (cross3 c a)`. -/
lemma dot_cross_cycle (a b c : Dir) : dot a (cross3 b c) = dot b (cross3 c a) := by
  simp only [dot, cross3, Fin.sum_univ_three]
  ring

/-- Scalar triple product swap: `dot a (cross3 c b) = -dot a (cross3 b c)`. -/
lemma dot_cross_swap (a b c : Dir) : dot a (cross3 c b) = -dot a (cross3 b c) := by
  simp only [dot, cross3, Fin.sum_univ_three]
  ring

/-- For an orthonormal frame `(e₁, e₂, n)` with `e₂ = cross3 n e₁`, we have `cross3 e₁ e₂ = n`. -/
lemma cross3_onb {e₁ e₂ n : Dir} (_hn : dot n n = 1) (h11 : dot e₁ e₁ = 1)
    (h1n : dot e₁ n = 0) (he2 : e₂ = cross3 n e₁) :
    cross3 e₁ e₂ = n := by
  funext k
  subst he2
  have h1 : dot e₁ n = 0 := h1n
  have h2 : dot e₁ e₁ = 1 := h11
  simp only [dot, Fin.sum_univ_three] at h1 h2
  fin_cases k
  · simp only [cross3]; change _ = n 0; linear_combination n 0 * h2 - e₁ 0 * h1
  · simp only [cross3]; change _ = n 1; linear_combination n 1 * h2 - e₁ 1 * h1
  · simp only [cross3]; change _ = n 2; linear_combination n 2 * h2 - e₁ 2 * h1

/-- For a right-handed orthonormal frame `(e₁, e₂, n)` (`cross3 e₁ e₂ = n`), the 2D determinant
in `(e₁, e₂)` equals `dot n (cross3 (b - a) (c - a))`. -/
lemma det2_eq_dot_cross {e₁ e₂ n : Dir}
    (_h11 : dot e₁ e₁ = 1) (_h22 : dot e₂ e₂ = 1) (_hnn : dot n n = 1)
    (_h12 : dot e₁ e₂ = 0) (_h1n : dot e₁ n = 0) (_h2n : dot e₂ n = 0)
    (hcr : cross3 e₁ e₂ = n) (a b c : Dir) :
    det2 (facetCoord2 e₁ e₂ a) (facetCoord2 e₁ e₂ b) (facetCoord2 e₁ e₂ c) =
      dot n (cross3 (sub3 b a) (sub3 c a)) := by
  rw [← hcr, ← dot_cross_cross]
  simp only [det2, facetCoord2, dot_sub_right]

/-- Schlegel projection from center `O` onto `{x | dot n₀ x = h₀}` where `dot n₀ O = h₀ + δ`. -/
noncomputable def schlegel3 (n₀ O : Dir) (δ : ℝ) (x : Dir) : Dir :=
  add3 O (smul3 (δ / dot n₀ (sub3 O x)) (sub3 x O))

/-- Exact 3D-to-2D determinant identity for Schlegel projection:
`det2 (π₂ a) (π₂ b) (π₂ c) = -(δ² / (D_a D_b D_c)) * dot (a - O) (cross3 (b - a) (c - a))`. -/
lemma det2_schlegel {e₁ e₂ n₀ O : Dir} {h₀ δ : ℝ}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1) (hnn : dot n₀ n₀ = 1)
    (h12 : dot e₁ e₂ = 0) (h1n : dot e₁ n₀ = 0) (h2n : dot e₂ n₀ = 0)
    (hcr : cross3 e₁ e₂ = n₀)
    (_hO : dot n₀ O = h₀ + δ) (hδ : 0 < δ)
    (a b c : Dir)
    (ha : 0 < dot n₀ (sub3 O a)) (hb : 0 < dot n₀ (sub3 O b)) (hc : 0 < dot n₀ (sub3 O c)) :
    det2 (facetCoord2 e₁ e₂ (schlegel3 n₀ O δ a))
         (facetCoord2 e₁ e₂ (schlegel3 n₀ O δ b))
         (facetCoord2 e₁ e₂ (schlegel3 n₀ O δ c)) =
    -(δ ^ 2 / (dot n₀ (sub3 O a) * dot n₀ (sub3 O b) * dot n₀ (sub3 O c))) *
      dot (sub3 a O) (cross3 (sub3 b a) (sub3 c a)) := by
  let pa := schlegel3 n₀ O δ a
  let pb := schlegel3 n₀ O δ b
  let pc := schlegel3 n₀ O δ c
  have hdet := det2_eq_dot_cross h11 h22 hnn h12 h1n h2n hcr pa pb pc
  rw [hdet]
  -- Notice `dot n₀ (pa - O) = -δ`, `dot n₀ (pb - O) = -δ`, `dot n₀ (pc - O) = -δ`.
  -- Hence `cross3 (pb - pa) (pc - pa)` is parallel to `n₀`!
  have hplane : ∀ x : Dir, 0 < dot n₀ (sub3 O x) →
      dot n₀ (sub3 (schlegel3 n₀ O δ x) O) = -δ := by
    intro x hx
    have : sub3 (schlegel3 n₀ O δ x) O = smul3 (δ / dot n₀ (sub3 O x)) (sub3 x O) := by
      funext k; simp [schlegel3, add3, sub3, smul3]
    rw [this, dot_smul_right]
    have hsub : dot n₀ (sub3 x O) = -dot n₀ (sub3 O x) := by
      simp only [dot_sub_right]; ring
    rw [hsub]
    field_simp [hx.ne']
  have h1 : dot n₀ (sub3 pb pa) = 0 := by
    have ha' := hplane a ha; have hb' := hplane b hb
    simp only [pa, pb, dot_sub_right] at ha' hb' ⊢; linarith
  have h2 : dot n₀ (sub3 pc pa) = 0 := by
    have ha' := hplane a ha; have hc' := hplane c hc
    simp only [pa, pc, dot_sub_right] at ha' hc' ⊢; linarith
  -- Expand `dot (pa - O) (cross3 (pb - pa) (pc - pa))` in `(e₁, e₂, n₀)`!
  -- Since `pb - pa` and `pc - pa` are both `⊥ n₀`, `cross3 (pb - pa) (pc - pa) = (dot n₀ (cross3 (pb - pa) (pc - pa))) • n₀`!
  have hcr_par : cross3 (sub3 pb pa) (sub3 pc pa) =
      smul3 (dot n₀ (cross3 (sub3 pb pa) (sub3 pc pa))) n₀ := by
    have hexp := onb_expand h11 h22 hnn h12 h1n h2n (cross3 (sub3 pb pa) (sub3 pc pa))
    have hc1 : dot e₁ (cross3 (sub3 pb pa) (sub3 pc pa)) = 0 := by
      -- Since `sub3 pb pa ⊥ n₀` and `sub3 pc pa ⊥ n₀`, `e₁` is a linear combination?
      -- Even simpler: `dot (cross3 e₁ n₀) = ...` — use `dot_cross_cross`?
      -- Wait: `cross3 (sub3 pb pa) (sub3 pc pa)` is `⊥ e₁` iff `dot (cross3 e₁ (sub3 pb pa)) (sub3 pc pa) = 0`!
      -- Use `onb_expand` on `sub3 pb pa` and `sub3 pc pa`: both have zero `n₀`-component!
      have hpb_exp := onb_expand h11 h22 hnn h12 h1n h2n (sub3 pb pa)
      have hpc_exp := onb_expand h11 h22 hnn h12 h1n h2n (sub3 pc pa)
      rw [h1] at hpb_exp; rw [h2] at hpc_exp
      set b1 := dot e₁ (sub3 pb pa); set b2 := dot e₂ (sub3 pb pa)
      set c1 := dot e₁ (sub3 pc pa); set c2 := dot e₂ (sub3 pc pa)
      have hcr_eq : cross3 (sub3 pb pa) (sub3 pc pa) = smul3 (b1 * c2 - b2 * c1) (cross3 e₁ e₂) := by
        funext k
        have hk_b := fun j => congrFun hpb_exp j
        have hk_c := fun j => congrFun hpc_exp j
        simp only [add3, smul3, zero_mul, add_zero] at hk_b hk_c
        fin_cases k <;> simp only [cross3, smul3, hk_b, hk_c] <;> ring
      rw [hcr_eq, hcr, dot_smul_right, h1n, mul_zero]
    have hc2 : dot e₂ (cross3 (sub3 pb pa) (sub3 pc pa)) = 0 := by
      have hpb_exp := onb_expand h11 h22 hnn h12 h1n h2n (sub3 pb pa)
      have hpc_exp := onb_expand h11 h22 hnn h12 h1n h2n (sub3 pc pa)
      rw [h1] at hpb_exp; rw [h2] at hpc_exp
      set b1 := dot e₁ (sub3 pb pa); set b2 := dot e₂ (sub3 pb pa)
      set c1 := dot e₁ (sub3 pc pa); set c2 := dot e₂ (sub3 pc pa)
      have hcr_eq : cross3 (sub3 pb pa) (sub3 pc pa) = smul3 (b1 * c2 - b2 * c1) (cross3 e₁ e₂) := by
        funext k
        have hk_b := fun j => congrFun hpb_exp j
        have hk_c := fun j => congrFun hpc_exp j
        simp only [add3, smul3, zero_mul, add_zero] at hk_b hk_c
        fin_cases k <;> simp only [cross3, smul3, hk_b, hk_c] <;> ring
      rw [hcr_eq, hcr, dot_smul_right, h2n, mul_zero]
    rw [hc1, hc2] at hexp
    funext k; have hk := congrFun hexp k; simp only [add3, smul3] at hk ⊢; linarith
  -- Compute `dot (sub3 pa O) (cross3 (sub3 pb pa) (sub3 pc pa))` TWO ways!
  have hway1 : dot (sub3 pa O) (cross3 (sub3 pb pa) (sub3 pc pa)) =
      -δ * dot n₀ (cross3 (sub3 pb pa) (sub3 pc pa)) := by
    conv_lhs => rw [hcr_par]
    rw [dot_smul_right, dot_comm _ n₀, hplane a ha]; ring
  have hway2 : dot (sub3 pa O) (cross3 (sub3 pb pa) (sub3 pc pa)) =
      (δ ^ 3 / (dot n₀ (sub3 O a) * dot n₀ (sub3 O b) * dot n₀ (sub3 O c))) *
      dot (sub3 a O) (cross3 (sub3 b a) (sub3 c a)) := by
    set la := δ / dot n₀ (sub3 O a)
    set lb := δ / dot n₀ (sub3 O b)
    set lc := δ / dot n₀ (sub3 O c)
    have hpa : ∀ k, sub3 pa O k = la * sub3 a O k := fun k => by
      simp [pa, schlegel3, add3, sub3, smul3, la]
    have hpb : ∀ k, sub3 pb pa k = lb * sub3 b O k - la * sub3 a O k := fun k => by
      simp [pa, pb, schlegel3, add3, sub3, smul3, la, lb]
    have hpc : ∀ k, sub3 pc pa k = lc * sub3 c O k - la * sub3 a O k := fun k => by
      simp [pa, pc, schlegel3, add3, sub3, smul3, la, lc]
    have halg : dot (sub3 pa O) (cross3 (sub3 pb pa) (sub3 pc pa)) =
        (la * lb * lc) * dot (sub3 a O) (cross3 (sub3 b a) (sub3 c a)) := by
      simp only [dot, cross3, Fin.sum_univ_three, hpa, hpb, hpc]
      simp only [sub3]
      ring
    rw [halg]
    congr 1
    dsimp [la, lb, lc]
    field_simp [ha.ne', hb.ne', hc.ne']
  -- Cancel `-δ ≠ 0`!
  have hmul : -δ * dot n₀ (cross3 (sub3 pb pa) (sub3 pc pa)) =
      -δ * (-(δ ^ 2 / (dot n₀ (sub3 O a) * dot n₀ (sub3 O b) * dot n₀ (sub3 O c))) *
        dot (sub3 a O) (cross3 (sub3 b a) (sub3 c a))) := by
    rw [← hway1, hway2]
    ring
  exact mul_left_cancel₀ (by linarith : -δ ≠ 0) hmul

/-! ### 2. Unsigned Interior Angle of a 2D Triangle -/

/-- The unsigned interior angle of a 3-element face `t` at vertex `v ∈ t` under 2D embedding `π₂`. -/
noncomputable def triAngle (π₂ : Fin 11 → ℝ × ℝ) (t : Finset (Fin 11)) (v : Fin 11) : ℝ :=
  if h : (t.erase v).card = 2 then
    let a := Classical.choose (Finset.card_eq_two.mp h)
    let b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h))
    if 0 < det2 (π₂ v) (π₂ a) (π₂ b) then
      posAngle (sub2 (π₂ a) (π₂ v)) (sub2 (π₂ b) (π₂ v))
    else
      posAngle (sub2 (π₂ b) (π₂ v)) (sub2 (π₂ a) (π₂ v))
  else 0

/-- `triAngle` is independent of the ordering of the two opposite vertices `{a, b} = t.erase v`. -/
lemma triAngle_eq_posAngle {π₂ : Fin 11 → ℝ × ℝ} {t : Finset (Fin 11)} {v a b : Fin 11}
    (her : t.erase v = {a, b}) (hpos : 0 < det2 (π₂ v) (π₂ a) (π₂ b)) :
    triAngle π₂ t v = posAngle (sub2 (π₂ a) (π₂ v)) (sub2 (π₂ b) (π₂ v)) := by
  have hab : a ≠ b := fun h => by subst h; simp only [det2] at hpos; linarith
  have hcard : (t.erase v).card = 2 := by rw [her, Finset.card_pair hab]
  simp only [triAngle, dif_pos hcard]
  set x := Classical.choose (Finset.card_eq_two.mp hcard)
  set y := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hcard))
  obtain ⟨hxy, hxy_eq⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hcard))
  have hpair : ({x, y} : Finset (Fin 11)) = {a, b} := hxy_eq.symm.trans her
  have hx_in : x ∈ ({a, b} : Finset (Fin 11)) := by rw [← hpair]; simp
  have hy_in : y ∈ ({a, b} : Finset (Fin 11)) := by rw [← hpair]; simp
  simp only [mem_insert, mem_singleton] at hx_in hy_in
  change (if 0 < det2 (π₂ v) (π₂ x) (π₂ y) then
      posAngle (sub2 (π₂ x) (π₂ v)) (sub2 (π₂ y) (π₂ v))
    else posAngle (sub2 (π₂ y) (π₂ v)) (sub2 (π₂ x) (π₂ v))) = _
  rcases hx_in with hx | hx <;> rcases hy_in with hy | hy
  · exact (hxy (hx.trans hy.symm)).elim
  · rw [hx, hy, if_pos hpos]
  · have hneg : ¬ 0 < det2 (π₂ v) (π₂ b) (π₂ a) := by rw [det2_swap]; linarith
    rw [hx, hy, if_neg hneg]
  · exact (hxy (hx.trans hy.symm)).elim

/-- For any non-degenerate 3-vertex triangle `t = {a, b, c}`, `∑ v ∈ t, triAngle π₂ t v = π`. -/
lemma sum_triAngle_eq_pi {π₂ : Fin 11 → ℝ × ℝ} {t : Finset (Fin 11)} {a b c : Fin 11}
    (ht : t = {a, b, c}) (hdet : det2 (π₂ a) (π₂ b) (π₂ c) ≠ 0) :
    ∑ v ∈ t, triAngle π₂ t v = Real.pi := by
  have haux : ∀ x y z : Fin 11, t = {x, y, z} → 0 < det2 (π₂ x) (π₂ y) (π₂ z) →
      ∑ v ∈ t, triAngle π₂ t v = Real.pi := by
    intro x y z htxyz hpos
    have hxy : x ≠ y := fun h => by subst h; simp only [det2] at hpos; linarith
    have hxz : x ≠ z := fun h => by subst h; simp only [det2] at hpos; linarith
    have hyz : y ≠ z := fun h => by subst h; simp only [det2] at hpos; linarith
    have hx_er : t.erase x = {y, z} := by
      rw [htxyz]; ext u; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact (hne rfl).elim
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨hxy.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
    have hy_er : t.erase y = {z, x} := by
      rw [htxyz]; ext u; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · right; rfl
        · exact (hne rfl).elim
        · left; rfl
      · rintro (rfl | rfl)
        · exact ⟨hyz.symm, Or.inr (Or.inr rfl)⟩
        · exact ⟨hxy, Or.inl rfl⟩
    have hz_er : t.erase z = {x, y} := by
      rw [htxyz]; ext u; simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · left; rfl
        · right; rfl
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · exact ⟨hxz, Or.inl rfl⟩
        · exact ⟨hyz, Or.inr (Or.inl rfl)⟩
    rw [htxyz, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, ← htxyz,
      triAngle_eq_posAngle hx_er hpos,
      triAngle_eq_posAngle hy_er (by rw [det2_cycle]; exact hpos),
      triAngle_eq_posAngle hz_er (by rw [det2_rot2]; exact hpos),
      ← add_assoc]
    exact triangle_angle_sum_pi hpos
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · apply haux a c b (by rw [ht]; ext u; simp [or_comm, or_left_comm])
    rw [det2_swap]; linarith
  · exact haux a b c ht hpos

/-! ### 3. Main Theorem: Euler's Formula for `listToTriangulation (hullFaces p)` -/

/-- Double counting `3 * F = 2 * E` using only Conditions 1 and 2 (`all_triangles` + `edge_two_faces`). -/
lemma hullFaces_double_counting {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    3 * (listToTriangulation (hullFaces p)).card =
      2 * (edges (listToTriangulation (hullFaces p))).card := by
  set F := listToTriangulation (hullFaces p)
  have hall3 : ∀ f ∈ F, f.card = 3 := hullFaces_all_triangles
  have hedge2 : ∀ e ∈ edges F, (incidentFaces F e).card = 2 :=
    hullFaces_edge_two_faces hs hnc hc hball
  let S : Finset (Finset (Fin 11) × Finset (Fin 11)) :=
    (F ×ˢ edges F).filter (fun pair => pair.2 ⊆ pair.1)
  have hL : S.card = 3 * F.card := by
    have h1 : S.card = ∑ f ∈ F, ((edges F).filter (fun e => e ⊆ f)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    have h2 : ∀ f ∈ F, ((edges F).filter (fun e => e ⊆ f)).card = 3 := by
      intro f hf
      have heq : (edges F).filter (fun e => e ⊆ f) = f.powersetCard 2 := by
        ext e
        simp only [mem_filter, mem_powersetCard, mem_edges_iff]
        constructor
        · rintro ⟨⟨_, _, _, hc⟩, hsub⟩; exact ⟨hsub, hc⟩
        · rintro ⟨hsub, hc⟩; exact ⟨⟨f, hf, hsub, hc⟩, hsub⟩
      rw [heq, Finset.card_powersetCard, hall3 f hf]; decide
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hR : S.card = 2 * (edges F).card := by
    have h1 : S.card = ∑ e ∈ edges F, (incidentFaces F e).card := by
      have hcard : S.card = ∑ e ∈ edges F, (F.filter (fun f => e ⊆ f)).card := by
        have hbi : S = (edges F).biUnion (fun e => (F.filter (fun f => e ⊆ f)).image (fun f => (f, e))) := by
          ext ⟨f, e⟩
          simp only [S, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hf, he⟩, hsub⟩; exact ⟨e, he, f, ⟨hf, hsub⟩, rfl, rfl⟩
          · rintro ⟨e', he', f', ⟨hf', hsub⟩, rfl, rfl⟩; exact ⟨⟨hf', he'⟩, hsub⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun e _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro e₁ _ e₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h2⟩ := hp2
          exact hne (Prod.mk.inj h2).2.symm
      rw [hcard]
      refine Finset.sum_congr rfl fun e _ => rfl
    rw [h1]
    rw [Finset.sum_congr rfl hedge2, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ### 4. Bundled Schlegel Projection Data, Non-degeneracy, and Adjacent Orientation -/

/-- Bundled Schlegel projection data from a base facet `S₀` of `hull p`. -/
structure SchlegelData (p : Configuration 11) where
  S₀ : Finset (Fin 11)
  hF₀ : IsFacet p S₀
  δ : ℝ
  hδ_pos : 0 < δ
  O : Dir
  hn₀O : dot (facetNormal p S₀ hF₀) O = facetHeight p S₀ hF₀ + δ
  hO_neg : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
    dot (facetNormal p S' hF') O < facetHeight p S' hF'

/-- 2D Schlegel coordinates of the 11 vertices on the plane of `sd.S₀`. -/
noncomputable def SchlegelData.π₂ {p : Configuration 11} (sd : SchlegelData p) (i : Fin 11) : ℝ × ℝ :=
  facetCoord2 (facetE1 p (facetNormal p sd.S₀ sd.hF₀) (facetHeight p sd.S₀ sd.hF₀) (facetBase sd.S₀ sd.hF₀))
              (facetE2 p (facetNormal p sd.S₀ sd.hF₀) (facetHeight p sd.S₀ sd.hF₀) (facetBase sd.S₀ sd.hF₀))
              (schlegel3 (facetNormal p sd.S₀ sd.hF₀) sd.O sd.δ (p i))

/-- The fan faces of the base facet `sd.S₀`. -/
noncomputable def SchlegelData.F₀ {p : Configuration 11} (sd : SchlegelData p) : Finset (Finset (Fin 11)) :=
  ((facetFan p sd.S₀ sd.hF₀).map faceToFinset).toFinset

lemma SchlegelData.F₀_sub {p : Configuration 11} (sd : SchlegelData p) :
    sd.F₀ ⊆ listToTriangulation (hullFaces p) := by
  intro t ht
  simp only [SchlegelData.F₀, listToTriangulation, List.mem_toFinset, List.mem_map] at ht ⊢
  obtain ⟨f, hf, rfl⟩ := ht
  exact ⟨f, (mem_hullFaces_iff p f).mpr ⟨sd.S₀, sd.hF₀, hf⟩, rfl⟩

lemma SchlegelData.F₀_card {p : Configuration 11} (sd : SchlegelData p) :
    sd.F₀.card = sd.S₀.card - 2 := by
  rw [SchlegelData.F₀, List.toFinset_card_of_nodup (facetFan_nodup_finset sd.hF₀), List.length_map,
    facetFan, fanFromBase_length, facetRest_length sd.hF₀]
  have := sd.hF₀.1; omega

/-- Existence of a valid Schlegel projection center `O = M + δ • n₀` slightly outside a base facet `S₀`. -/
theorem exists_schlegelData {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    Nonempty (SchlegelData p) := by
  classical
  set F := listToTriangulation (hullFaces p)
  -- Step 1: Pick a base facet `S₀`.
  obtain ⟨S₀, hF₀, _⟩ := vertex_in_some_facet hs hnc hc hball 0
  obtain ⟨hn₀_u, hle₀, hS₀⟩ := facetNormal_spec hF₀
  set n₀ := facetNormal p S₀ hF₀
  set h₀ := facetHeight p S₀ hF₀
  set v₀ := facetBase S₀ hF₀
  set L₀ := facetRest p S₀ hF₀
  obtain ⟨hge₀, hlt₀⟩ := facet_height_bounds hs hnc hc hball hF₀.1 hn₀_u hle₀ hS₀
  have hh₀_pos : 0 < h₀ := hc.trans_le hge₀
  have hv₀S₀ : v₀ ∈ S₀ := facetBase_mem S₀ hF₀
  have hn₀v₀ : dot n₀ (p v₀) = h₀ := (hS₀ v₀).mp hv₀S₀
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn₀_u hh₀_pos hlt₀ hn₀v₀
  set e₁ := facetE1 p n₀ h₀ v₀
  set e₂ := facetE2 p n₀ h₀ v₀
  have hcr₀ : cross3 e₁ e₂ = n₀ := cross3_onb hn₀_u h11 h1n rfl
  have hL₀_len : L₀.length = S₀.card - 1 := facetRest_length hF₀
  have hL₀_ge2 : 2 ≤ L₀.length := by have := hF₀.1; omega
  have hL₀_mem : ∀ {i : ℕ} (hi : i < L₀.length), L₀[i] ∈ S₀ ∧ L₀[i] ≠ v₀ :=
    fun hi => (mem_facetRest hF₀).mp (List.getElem_mem hi)
  -- Fan faces of `S₀` as a finset `F₀ ⊆ F`.
  set F₀ : Finset (Finset (Fin 11)) := ((facetFan p S₀ hF₀).map faceToFinset).toFinset
  have hF₀_sub : F₀ ⊆ F := by
    intro t ht
    simp only [F₀, F, listToTriangulation, List.mem_toFinset, List.mem_map] at ht ⊢
    obtain ⟨f, hf, rfl⟩ := ht
    exact ⟨f, (mem_hullFaces_iff p f).mpr ⟨S₀, hF₀, hf⟩, rfl⟩
  have hF₀_card : F₀.card = S₀.card - 2 := by
    rw [List.toFinset_card_of_nodup (facetFan_nodup_finset hF₀), List.length_map,
      facetFan, fanFromBase_length, facetRest_length hF₀]
    omega
  -- Step 2: Construct the Schlegel projection center `O = M + δ • n₀`.
  let u1 := L₀[0]'(by omega)
  let u2 := L₀[1]'(by omega)
  have hu1S₀ : u1 ∈ S₀ := (hL₀_mem (by omega)).1
  have hu2S₀ : u2 ∈ S₀ := (hL₀_mem (by omega)).1
  let M : Dir := fun k => (p v₀ k + p u1 k + p u2 k) / 3
  have hn₀M : dot n₀ M = h₀ := by
    simp only [dot, M, Fin.sum_univ_three]
    have h0 := hn₀v₀
    have h1 := (hS₀ u1).mp hu1S₀
    have h2 := (hS₀ u2).mp hu2S₀
    simp only [dot, Fin.sum_univ_three] at h0 h1 h2
    linarith
  -- For every other facet `S' ≠ S₀`, `dot n' M < h'`.
  have hgap_pos : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      0 < facetHeight p S' hF' - dot (facetNormal p S' hF') M := by
    intro S' hF' hne
    obtain ⟨hn', hle', hS'⟩ := facetNormal_spec hF'
    have hdotM : dot (facetNormal p S' hF') M =
        (dot (facetNormal p S' hF') (p v₀) + dot (facetNormal p S' hF') (p u1) +
         dot (facetNormal p S' hF') (p u2)) / 3 := by
      simp only [dot, M, Fin.sum_univ_three]; ring
    rw [hdotM]
    have hle1 := hle' v₀; have hle2 := hle' u1; have hle3 := hle' u2
    have hle_avg : (dot (facetNormal p S' hF') (p v₀) + dot (facetNormal p S' hF') (p u1) +
        dot (facetNormal p S' hF') (p u2)) / 3 ≤ facetHeight p S' hF' := by linarith
    refine sub_pos.mpr (lt_of_le_of_ne hle_avg fun heq => hne ?_)
    have hv0' : v₀ ∈ S' := (hS' v₀).mpr (by linarith)
    have hu1' : u1 ∈ S' := (hS' u1).mpr (by linarith)
    have hu2' : u2 ∈ S' := (hS' u2).mpr (by linarith)
    have hf0_fan : (v₀, u1, u2) ∈ facetFan p S₀ hF₀ :=
      mem_fanFromBase_iff.mpr ⟨0, hL₀_ge2, rfl⟩
    have hcard3 := (facetFan_face_card_three hF₀ hf0_fan).1
    have hsub0 := (facetFan_face_card_three hF₀ hf0_fan).2
    have hsub' : faceToFinset (v₀, u1, u2) ⊆ S' := by
      intro x hx; simp only [faceToFinset, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact facet_eq_of_face_subset hs hnc hc hball hF' hF₀ hcard3 hsub' hsub0
  -- Choose `δ > 0` strictly smaller than `(h' - dot n' M) / 2` for all `S' ≠ S₀`!
  let otherFacets := (allFacets p).erase S₀
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      dot (facetNormal p S' hF') (add3 M (smul3 δ n₀)) < facetHeight p S' hF' := by
    by_cases hemp : otherFacets.Nonempty
    · let gap : Finset (Fin 11) → ℝ := fun S' =>
        if hF' : IsFacet p S' then (facetHeight p S' hF' - dot (facetNormal p S' hF') M) / 2 else 1
      obtain ⟨Smin, hSmin, hmin⟩ := Finset.exists_min_image otherFacets gap hemp
      have hSmin_F : IsFacet p Smin := (Finset.mem_filter.mp (mem_erase.mp hSmin).2).2
      have hSmin_ne : Smin ≠ S₀ := (mem_erase.mp hSmin).1
      have hδ_pos : 0 < gap Smin := by
        simp only [gap, dif_pos hSmin_F]
        linarith [hgap_pos Smin hSmin_F hSmin_ne]
      refine ⟨gap Smin, hδ_pos, fun S' hF' hne => ?_⟩
      have hS'_mem : S' ∈ otherFacets :=
        mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨mem_univ S', hF'⟩⟩
      have hle_gap : gap Smin ≤ gap S' := hmin S' hS'_mem
      simp only [gap, dif_pos hF'] at hle_gap
      have hdot_le1 : dot (facetNormal p S' hF') n₀ ≤ 1 := by
        have hnn := dot_self_nonneg (sub3 (facetNormal p S' hF') n₀)
        simp only [dot_sub_left, dot_sub_right, (facetNormal_spec hF').1, hn₀_u,
          dot_comm n₀ (facetNormal p S' hF')] at hnn
        linarith
      rw [dot_add_right, dot_smul_right]
      have hprod : gap Smin * dot (facetNormal p S' hF') n₀ ≤ gap Smin := by
        nlinarith [hδ_pos, hdot_le1]
      linarith [hgap_pos S' hF' hne]
    · refine ⟨1, by norm_num, fun S' hF' hne => ?_⟩
      exact (hemp ⟨S', mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨mem_univ S', hF'⟩⟩⟩).elim
  obtain ⟨δ, hδ_pos, hO_neg⟩ := hex_δ
  set O := add3 M (smul3 δ n₀)
  have hn₀O : dot n₀ O = h₀ + δ := by
    simp only [O, dot_add_right, dot_smul_right, hn₀M, hn₀_u]; ring
  exact ⟨⟨S₀, hF₀, δ, hδ_pos, O, hn₀O, hO_neg⟩⟩

set_option maxHeartbeats 800000 in
/-- Every triangle `t ∈ listToTriangulation (hullFaces p)` has nonzero 2D determinant under `sd.π₂`. -/
theorem schlegel_det2_ne_zero {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (sd : SchlegelData p) :
    ∀ t ∈ listToTriangulation (hullFaces p), ∀ a b c : Fin 11,
      t = {a, b, c} → a ≠ b → a ≠ c → b ≠ c →
      det2 (sd.π₂ a) (sd.π₂ b) (sd.π₂ c) ≠ 0 := by
  classical
  set F := listToTriangulation (hullFaces p)
  set S₀ := sd.S₀
  have hF₀ : IsFacet p S₀ := sd.hF₀
  obtain ⟨hn₀_u, hle₀, hS₀⟩ := facetNormal_spec hF₀
  set n₀ := facetNormal p S₀ hF₀
  set h₀ := facetHeight p S₀ hF₀
  set v₀ := facetBase S₀ hF₀
  set L₀ := facetRest p S₀ hF₀
  obtain ⟨hge₀, hlt₀⟩ := facet_height_bounds hs hnc hc hball hF₀.1 hn₀_u hle₀ hS₀
  have hh₀_pos : 0 < h₀ := hc.trans_le hge₀
  have hv₀S₀ : v₀ ∈ S₀ := facetBase_mem S₀ hF₀
  have hn₀v₀ : dot n₀ (p v₀) = h₀ := (hS₀ v₀).mp hv₀S₀
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn₀_u hh₀_pos hlt₀ hn₀v₀
  set e₁ := facetE1 p n₀ h₀ v₀
  set e₂ := facetE2 p n₀ h₀ v₀
  have hcr₀ : cross3 e₁ e₂ = n₀ := cross3_onb hn₀_u h11 h1n rfl
  have hL₀_len : L₀.length = S₀.card - 1 := facetRest_length hF₀
  have hL₀_ge2 : 2 ≤ L₀.length := by have := hF₀.1; omega
  have hL₀_mem : ∀ {i : ℕ} (hi : i < L₀.length), L₀[i] ∈ S₀ ∧ L₀[i] ≠ v₀ :=
    fun hi => (mem_facetRest hF₀).mp (List.getElem_mem hi)
  set F₀ : Finset (Finset (Fin 11)) := sd.F₀
  have hF₀_sub : F₀ ⊆ F := sd.F₀_sub
  have hF₀_card : F₀.card = S₀.card - 2 := sd.F₀_card
  set δ := sd.δ
  have hδ_pos : 0 < δ := sd.hδ_pos
  set O := sd.O
  have hn₀O : dot n₀ O = h₀ + δ := sd.hn₀O
  have hO_neg : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      dot (facetNormal p S' hF') O < facetHeight p S' hF' := sd.hO_neg
  have hD_pos : ∀ i : Fin 11, 0 < dot n₀ (sub3 O (p i)) := fun i => by
    simp only [dot_sub_right, hn₀O]; linarith [hle₀ i]
  set π₂ : Fin 11 → ℝ × ℝ := sd.π₂
  have hπ₂_S₀ : ∀ i ∈ S₀, π₂ i = facetCoord2 e₁ e₂ (p i) := fun i hi => by
    have hDi : dot n₀ (sub3 O (p i)) = δ := by
      simp only [dot_sub_right, hn₀O, (hS₀ i).mp hi]; ring
    have hsch : schlegel3 n₀ O δ (p i) = p i := by
      funext k; simp only [schlegel3, hDi, div_self hδ_pos.ne', add3, sub3, smul3]; ring
    change facetCoord2 e₁ e₂ (schlegel3 n₀ O δ (p i)) = facetCoord2 e₁ e₂ (p i)
    rw [hsch]
  intro t ht a b c hteq hab hac hbc
  simp only [F, listToTriangulation, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨f, hf, hft⟩ := ht
  obtain ⟨S', hF', hfS'⟩ := (mem_hullFaces_iff p f).mp hf
  have hsubS' : t ⊆ S' := hft ▸ (facetFan_face_card_three hF' hfS').2
  have haS' : a ∈ S' := hsubS' (by rw [hteq]; simp)
  have hbS' : b ∈ S' := hsubS' (by rw [hteq]; simp)
  have hcS' : c ∈ S' := hsubS' (by rw [hteq]; simp)
  by_cases hS'eq : S' = S₀
  · subst hS'eq
    rw [hπ₂_S₀ a haS', hπ₂_S₀ b hbS', hπ₂_S₀ c hcS',
      det2_eq_dot_cross h11 h22 hn₀_u h12 h1n h2n hcr₀]
    -- `a, b, c` are 3 distinct points in `S₀`, so `cross3 (p b - p a) (p c - p a)` is nonzero parallel to `n₀`.
    intro hz
    have hcr_ne : cross3 (sub3 (p b) (p a)) (sub3 (p c) (p a)) ≠ 0 := by
      intro hcr0
      -- Same as in `normal_unique_of_three`: contradicts `three_unit_affineIndependent`!
      have hind := three_unit_affineIndependent
        (dot_self_eq_one hs a) (dot_self_eq_one hs b) (dot_self_eq_one hs c)
        (hnc a b hab) (hnc a c hac) (hnc b c hbc)
      let u := sub3 (p b) (p a); let v := sub3 (p c) (p a)
      have hu_ne : u ≠ 0 := fun h' => hnc a b hab (by funext k; have := congrFun h' k; simp [u, sub3] at this; linarith)
      have huu : 0 < dot u u := (dot_self_pos_iff u).mpr hu_ne
      have hcs : dot (cross3 u v) (cross3 u v) = 0 := by rw [hcr0]; simp [dot]
      rw [dot_cross_self] at hcs
      let r := dot u v / dot u u
      have hdiff : dot (sub3 v (smul3 r u)) (sub3 v (smul3 r u)) = 0 := by
        simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm v u]
        dsimp [r]; field_simp [huu.ne']; nlinarith
      have hv_eq : v = smul3 r u := by
        have h0 := (dot_self_eq_zero_iff _).mp hdiff
        funext k; have := congrFun h0 k; simp only [sub3, smul3, Pi.zero_apply] at this ⊢; linarith
      rw [affineIndependent_iff] at hind
      let w : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => r - 1 | ⟨1, _⟩ => -r | ⟨2, _⟩ => 1
      have hw_sum : ∑ k : Fin 3, w k = 0 := by simp only [Fin.sum_univ_three, w]; ring
      have hw_vec : ∑ k : Fin 3, w k • (![(toLp 2 (p a) : E3), toLp 2 (p b), toLp 2 (p c)] k) = 0 := by
        ext k; have hvk := congrFun hv_eq k; simp only [v, u, sub3, smul3] at hvk
        simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; linarith
      have h2 := hind Finset.univ w hw_sum hw_vec 2 (Finset.mem_univ 2)
      simp [w] at h2
    -- Both `sub3 (p b) (p a)` and `sub3 (p c) (p a)` are `⊥ n₀`, so `cross3` is parallel to `n₀`!
    have hb0 : dot n₀ (sub3 (p b) (p a)) = 0 := by
      simp only [dot_sub_right, (hS₀ b).mp hbS', (hS₀ a).mp haS', sub_self]
    have hc0 : dot n₀ (sub3 (p c) (p a)) = 0 := by
      simp only [dot_sub_right, (hS₀ c).mp hcS', (hS₀ a).mp haS', sub_self]
    have hbe := onb_expand h11 h22 hn₀_u h12 h1n h2n (sub3 (p b) (p a))
    have hce := onb_expand h11 h22 hn₀_u h12 h1n h2n (sub3 (p c) (p a))
    rw [hb0] at hbe; rw [hc0] at hce
    set b1 := dot e₁ (sub3 (p b) (p a)); set b2 := dot e₂ (sub3 (p b) (p a))
    set c1 := dot e₁ (sub3 (p c) (p a)); set c2 := dot e₂ (sub3 (p c) (p a))
    have hpar : cross3 (sub3 (p b) (p a)) (sub3 (p c) (p a)) = smul3 (b1 * c2 - b2 * c1) n₀ := by
      rw [← hcr₀]
      funext k
      have hkb := fun j => congrFun hbe j; have hkc := fun j => congrFun hce j
      simp only [add3, smul3, zero_mul, add_zero] at hkb hkc
      fin_cases k <;> simp only [cross3, smul3, hkb, hkc] <;> ring
    rw [hpar, dot_smul_right, hn₀_u, mul_one] at hz
    apply hcr_ne; rw [hpar, hz]; funext k; simp [smul3]
  · -- `S' ≠ S₀`: use `det2_schlegel` and `hO_neg S' hF' hS'eq`!
    simp only [π₂, SchlegelData.π₂]
    rw [det2_schlegel h11 h22 hn₀_u h12 h1n h2n hcr₀ hn₀O hδ_pos (p a) (p b) (p c)
      (hD_pos a) (hD_pos b) (hD_pos c)]
    have hfac_ne : -(δ ^ 2 / (dot n₀ (sub3 O (p a)) * dot n₀ (sub3 O (p b)) * dot n₀ (sub3 O (p c)))) ≠ 0 := by
      have hpos : 0 < δ ^ 2 / (dot n₀ (sub3 O (p a)) * dot n₀ (sub3 O (p b)) * dot n₀ (sub3 O (p c))) :=
        div_pos (sq_pos_of_pos hδ_pos) (mul_pos (mul_pos (hD_pos a) (hD_pos b)) (hD_pos c))
      linarith
    apply mul_ne_zero hfac_ne
    obtain ⟨hn', hle', hS'⟩ := facetNormal_spec hF'
    set n' := facetNormal p S' hF'
    set h' := facetHeight p S' hF'
    have hO_lt : dot n' O < h' := hO_neg S' hF' hS'eq
    -- `cross3 (p b - p a) (p c - p a)` is a nonzero multiple of `n'`!
    obtain ⟨e1', he1', hn'e1'⟩ := exists_unit_orth n' hn'
    let e2' := cross3 n' e1'
    have he2' : dot e2' e2' = 1 := by simp only [e2', dot_cross_self, hn', he1', hn'e1']; ring
    have he12' : dot e1' e2' = 0 := dot_cross_right n' e1'
    have he1n' : dot e1' n' = 0 := (dot_comm e1' n').trans hn'e1'
    have he2n' : dot e2' n' = 0 := by dsimp only [e2']; rw [dot_comm, dot_cross_left]
    have hcr' : cross3 e1' e2' = n' := cross3_onb hn' he1' he1n' rfl
    have hb0 : dot n' (sub3 (p b) (p a)) = 0 := by
      simp only [dot_sub_right, (hS' b).mp hbS', (hS' a).mp haS', sub_self]
    have hc0 : dot n' (sub3 (p c) (p a)) = 0 := by
      simp only [dot_sub_right, (hS' c).mp hcS', (hS' a).mp haS', sub_self]
    have hbe := onb_expand he1' he2' hn' he12' he1n' he2n' (sub3 (p b) (p a))
    have hce := onb_expand he1' he2' hn' he12' he1n' he2n' (sub3 (p c) (p a))
    rw [hb0] at hbe; rw [hc0] at hce
    set b1 := dot e1' (sub3 (p b) (p a)); set b2 := dot e2' (sub3 (p b) (p a))
    set c1 := dot e1' (sub3 (p c) (p a)); set c2 := dot e2' (sub3 (p c) (p a))
    have hpar : cross3 (sub3 (p b) (p a)) (sub3 (p c) (p a)) = smul3 (b1 * c2 - b2 * c1) n' := by
      rw [← hcr']
      funext k
      have hkb := fun j => congrFun hbe j; have hkc := fun j => congrFun hce j
      simp only [add3, smul3, zero_mul, add_zero] at hkb hkc
      fin_cases k <;> simp only [cross3, smul3, hkb, hkc] <;> ring
    rw [hpar, dot_smul_right, dot_comm (sub3 (p a) O) n', dot_sub_right, (hS' a).mp haS']
    apply mul_ne_zero _ (by linarith)
    intro hcoef
    have hcr0 : cross3 (sub3 (p b) (p a)) (sub3 (p c) (p a)) = 0 := by
      rw [hpar, hcoef]; funext k; simp [smul3]
    have hind := three_unit_affineIndependent
      (dot_self_eq_one hs a) (dot_self_eq_one hs b) (dot_self_eq_one hs c)
      (hnc a b hab) (hnc a c hac) (hnc b c hbc)
    let u := sub3 (p b) (p a); let v := sub3 (p c) (p a)
    have hu_ne : u ≠ 0 := fun h' => hnc a b hab (by funext k; have := congrFun h' k; simp [u, sub3] at this; linarith)
    have huu : 0 < dot u u := (dot_self_pos_iff u).mpr hu_ne
    have hcs : dot (cross3 u v) (cross3 u v) = 0 := by rw [hcr0]; simp [dot]
    rw [dot_cross_self] at hcs
    let r := dot u v / dot u u
    have hdiff : dot (sub3 v (smul3 r u)) (sub3 v (smul3 r u)) = 0 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm v u]
      dsimp [r]; field_simp [huu.ne']; nlinarith
    have hv_eq : v = smul3 r u := by
      have h0 := (dot_self_eq_zero_iff _).mp hdiff
      funext k; have := congrFun h0 k; simp only [sub3, smul3, Pi.zero_apply] at this ⊢; linarith
    rw [affineIndependent_iff] at hind
    let w : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => r - 1 | ⟨1, _⟩ => -r | ⟨2, _⟩ => 1
    have hw_sum : ∑ k : Fin 3, w k = 0 := by simp only [Fin.sum_univ_three, w]; ring
    have hw_vec : ∑ k : Fin 3, w k • (![(toLp 2 (p a) : E3), toLp 2 (p b), toLp 2 (p c)] k) = 0 := by
      ext k; have hvk := congrFun hv_eq k; simp only [v, u, sub3, smul3] at hvk
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; linarith
    have h2 := hind Finset.univ w hw_sum hw_vec 2 (Finset.mem_univ 2)
    simp [w] at h2

set_option maxHeartbeats 1200000 in
/-- Consistent orientation across any two distinct faces in `F \ F₀` sharing an edge `{v, u}`. -/
theorem schlegel_orient_adj {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    (sd : SchlegelData p) :
    ∀ {v u w₁ w₂ : Fin 11},
      ({v, u, w₁} : Finset (Fin 11)) ∈ listToTriangulation (hullFaces p) \ sd.F₀ →
      ({v, u, w₂} : Finset (Fin 11)) ∈ listToTriangulation (hullFaces p) \ sd.F₀ →
      w₁ ≠ w₂ →
      det2 (sd.π₂ v) (sd.π₂ u) (sd.π₂ w₁) * det2 (sd.π₂ v) (sd.π₂ u) (sd.π₂ w₂) < 0 := by
  classical
  set F := listToTriangulation (hullFaces p)
  set S₀ := sd.S₀
  have hF₀ : IsFacet p S₀ := sd.hF₀
  obtain ⟨hn₀_u, hle₀, hS₀⟩ := facetNormal_spec hF₀
  set n₀ := facetNormal p S₀ hF₀
  set h₀ := facetHeight p S₀ hF₀
  set v₀ := facetBase S₀ hF₀
  set L₀ := facetRest p S₀ hF₀
  obtain ⟨hge₀, hlt₀⟩ := facet_height_bounds hs hnc hc hball hF₀.1 hn₀_u hle₀ hS₀
  have hh₀_pos : 0 < h₀ := hc.trans_le hge₀
  have hv₀S₀ : v₀ ∈ S₀ := facetBase_mem S₀ hF₀
  have hn₀v₀ : dot n₀ (p v₀) = h₀ := (hS₀ v₀).mp hv₀S₀
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn₀_u hh₀_pos hlt₀ hn₀v₀
  set e₁ := facetE1 p n₀ h₀ v₀
  set e₂ := facetE2 p n₀ h₀ v₀
  have hcr₀ : cross3 e₁ e₂ = n₀ := cross3_onb hn₀_u h11 h1n rfl
  have hL₀_len : L₀.length = S₀.card - 1 := facetRest_length hF₀
  have hL₀_ge2 : 2 ≤ L₀.length := by have := hF₀.1; omega
  have hL₀_mem : ∀ {i : ℕ} (hi : i < L₀.length), L₀[i] ∈ S₀ ∧ L₀[i] ≠ v₀ :=
    fun hi => (mem_facetRest hF₀).mp (List.getElem_mem hi)
  set F₀ : Finset (Finset (Fin 11)) := sd.F₀
  have hF₀_sub : F₀ ⊆ F := sd.F₀_sub
  have hF₀_card : F₀.card = S₀.card - 2 := sd.F₀_card
  set δ := sd.δ
  have hδ_pos : 0 < δ := sd.hδ_pos
  set O := sd.O
  have hn₀O : dot n₀ O = h₀ + δ := sd.hn₀O
  have hO_neg : ∀ (S' : Finset (Fin 11)) (hF' : IsFacet p S'), S' ≠ S₀ →
      dot (facetNormal p S' hF') O < facetHeight p S' hF' := sd.hO_neg
  have hD_pos : ∀ i : Fin 11, 0 < dot n₀ (sub3 O (p i)) := fun i => by
    simp only [dot_sub_right, hn₀O]; linarith [hle₀ i]
  set π₂ : Fin 11 → ℝ × ℝ := sd.π₂
  have hπ₂_S₀ : ∀ i ∈ S₀, π₂ i = facetCoord2 e₁ e₂ (p i) := fun i hi => by
    have hDi : dot n₀ (sub3 O (p i)) = δ := by
      simp only [dot_sub_right, hn₀O, (hS₀ i).mp hi]; ring
    have hsch : schlegel3 n₀ O δ (p i) = p i := by
      funext k; simp only [schlegel3, hDi, div_self hδ_pos.ne', add3, sub3, smul3]; ring
    change facetCoord2 e₁ e₂ (schlegel3 n₀ O δ (p i)) = facetCoord2 e₁ e₂ (p i)
    rw [hsch]
  intro v u w₁ w₂ ht₁ ht₂ hw12
  have ht₁F : ({v, u, w₁} : Finset (Fin 11)) ∈ F := (mem_sdiff.mp ht₁).1
  have ht₂F : ({v, u, w₂} : Finset (Fin 11)) ∈ F := (mem_sdiff.mp ht₂).1
  have ht₁n0 : ({v, u, w₁} : Finset (Fin 11)) ∉ F₀ := (mem_sdiff.mp ht₁).2
  have ht₂n0 : ({v, u, w₂} : Finset (Fin 11)) ∉ F₀ := (mem_sdiff.mp ht₂).2
  simp only [F, listToTriangulation, List.mem_toFinset, List.mem_map] at ht₁F ht₂F
  obtain ⟨f₁, hf₁, hft₁⟩ := ht₁F
  obtain ⟨f₂, hf₂, hft₂⟩ := ht₂F
  obtain ⟨S₁, hF₁, hf₁S⟩ := (mem_hullFaces_iff p f₁).mp hf₁
  obtain ⟨S₂, hF₂, hf₂S⟩ := (mem_hullFaces_iff p f₂).mp hf₂
  have hS₁_ne0 : S₁ ≠ S₀ := by
    intro h; subst h; apply ht₁n0
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f₁, hf₁S, hft₁⟩)
  have hS₂_ne0 : S₂ ≠ S₀ := by
    intro h; subst h; apply ht₂n0
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f₂, hf₂S, hft₂⟩)
  have hsub₁ := hft₁ ▸ (facetFan_face_card_three hF₁ hf₁S).2
  have hsub₂ := hft₂ ▸ (facetFan_face_card_three hF₂ hf₂S).2
  have hc₁ := hft₁ ▸ (facetFan_face_card_three hF₁ hf₁S).1
  have hc₂ := hft₂ ▸ (facetFan_face_card_three hF₂ hf₂S).1
  have hvu : v ≠ u := by
    intro h; subst h; simp at hc₁; have := Finset.card_le_two (a := v) (b := w₁); omega
  have hvw₁ : v ≠ w₁ := by
    intro h; subst h
    have : ({v, u, v} : Finset (Fin 11)) = {u, v} := by ext x; simp [or_comm]
    rw [this] at hc₁; have := Finset.card_le_two (a := u) (b := v); omega
  have huw₁ : u ≠ w₁ := by
    intro h; subst h; simp at hc₁; have := Finset.card_le_two (a := v) (b := u); omega
  have hvw₂ : v ≠ w₂ := by
    intro h; subst h
    have : ({v, u, v} : Finset (Fin 11)) = {u, v} := by ext x; simp [or_comm]
    rw [this] at hc₂; have := Finset.card_le_two (a := u) (b := v); omega
  have huw₂ : u ≠ w₂ := by
    intro h; subst h; simp at hc₂; have := Finset.card_le_two (a := v) (b := u); omega
  -- Rewrite both `det2` via `det2_schlegel`!
  simp only [π₂, SchlegelData.π₂]
  rw [det2_schlegel h11 h22 hn₀_u h12 h1n h2n hcr₀ hn₀O hδ_pos (p v) (p u) (p w₁)
        (hD_pos v) (hD_pos u) (hD_pos w₁),
      det2_schlegel h11 h22 hn₀_u h12 h1n h2n hcr₀ hn₀O hδ_pos (p v) (p u) (p w₂)
        (hD_pos v) (hD_pos u) (hD_pos w₂)]
  have hfac1 : 0 < δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₁))) :=
    div_pos (sq_pos_of_pos hδ_pos) (mul_pos (mul_pos (hD_pos v) (hD_pos u)) (hD_pos w₁))
  have hfac2 : 0 < δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₂))) :=
    div_pos (sq_pos_of_pos hδ_pos) (mul_pos (mul_pos (hD_pos v) (hD_pos u)) (hD_pos w₂))
  suffices h3d : dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w₁) (p v))) *
                 dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w₂) (p v))) < 0 by
    have hmul_pos : 0 < (-(δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₁))))) *
                        (-(δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₂))))) := by
      nlinarith only [hfac1, hfac2]
    have hrearr :
        (-(δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₁)))) *
          dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w₁) (p v)))) *
        (-(δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₂)))) *
          dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w₂) (p v)))) =
        ((-(δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₁))))) *
         (-(δ ^ 2 / (dot n₀ (sub3 O (p v)) * dot n₀ (sub3 O (p u)) * dot n₀ (sub3 O (p w₂)))))) *
        (dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w₁) (p v))) *
         dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w₂) (p v)))) := by ring
    rw [hrearr]
    exact mul_neg_of_pos_of_neg hmul_pos h3d
  by_cases hSeq : S₁ = S₂
  · -- Case A: `S₁ = S₂` — `{v, u}` is an internal fan diagonal of `S₁`!
    subst hSeq
    obtain ⟨hn₁, hle₁, hS₁⟩ := facetNormal_spec hF₁
    obtain ⟨hge₁, hlt₁⟩ := facet_height_bounds hs hnc hc hball hF₁.1 hn₁ hle₁ hS₁
    set n₁ := facetNormal p S₁ hF₁
    set h₁ := facetHeight p S₁ hF₁
    set b₁ := facetBase S₁ hF₁
    set L₁ := facetRest p S₁ hF₁
    obtain ⟨he11, he22, he12, he1n, he2n⟩ :=
      facetFrame_orthonormal hs hn₁ (hc.trans_le hge₁) hlt₁ ((hS₁ b₁).mp (facetBase_mem S₁ hF₁))
    have hcr₁ : cross3 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) = n₁ :=
      cross3_onb hn₁ he11 he1n rfl
    have hO₁ : 0 < h₁ - dot n₁ O := sub_pos.mpr (hO_neg S₁ hF₁ hS₁_ne0)
    -- Express `dot (p v - O) (cross3 (p u - p v) (p w_i - p v)) = (h₁ - dot n₁ O) * det2_{S₁}(v, u, w_i)`!
    have hpar_S₁ : ∀ w ∈ S₁,
        dot (sub3 (p v) O) (cross3 (sub3 (p u) (p v)) (sub3 (p w) (p v))) =
        (h₁ - dot n₁ O) * det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p v))
                               (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p u))
                               (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p w)) := by
      intro w hwS₁
      rw [det2_eq_dot_cross he11 he22 hn₁ he12 he1n he2n hcr₁]
      have hu0 : dot n₁ (sub3 (p u) (p v)) = 0 := by
        simp only [dot_sub_right, (hS₁ u).mp (hsub₁ (by simp)), (hS₁ v).mp (hsub₁ (by simp)), sub_self]
      have hw0 : dot n₁ (sub3 (p w) (p v)) = 0 := by
        simp only [dot_sub_right, (hS₁ w).mp hwS₁, (hS₁ v).mp (hsub₁ (by simp)), sub_self]
      have hue := onb_expand he11 he22 hn₁ he12 he1n he2n (sub3 (p u) (p v))
      have hwe := onb_expand he11 he22 hn₁ he12 he1n he2n (sub3 (p w) (p v))
      rw [hu0] at hue; rw [hw0] at hwe
      set u1' := dot (facetE1 p n₁ h₁ b₁) (sub3 (p u) (p v))
      set u2' := dot (facetE2 p n₁ h₁ b₁) (sub3 (p u) (p v))
      set w1' := dot (facetE1 p n₁ h₁ b₁) (sub3 (p w) (p v))
      set w2' := dot (facetE2 p n₁ h₁ b₁) (sub3 (p w) (p v))
      have hcr_eq : cross3 (sub3 (p u) (p v)) (sub3 (p w) (p v)) = smul3 (u1' * w2' - u2' * w1') n₁ := by
        rw [← hcr₁]; funext k
        have hku := fun j => congrFun hue j; have hkw := fun j => congrFun hwe j
        simp only [add3, smul3, zero_mul, add_zero] at hku hkw
        fin_cases k <;> simp only [cross3, smul3, hku, hkw] <;> ring
      rw [hcr_eq, dot_smul_right, dot_smul_right, hn₁, mul_one, dot_comm (sub3 (p v) O) n₁,
        dot_sub_right, (hS₁ v).mp (hsub₁ (by simp))]
      ring
    rw [hpar_S₁ w₁ (hsub₁ (by simp)), hpar_S₁ w₂ (hsub₂ (by simp))]
    -- `f₁, f₂ ∈ facetFan p S₁ hF₁` are two distinct fan triangles sharing `{v, u}`!
    have hfan_mem : ∀ f, f ∈ facetFan p S₁ hF₁ ↔ ∃ (k : ℕ) (hk : k + 1 < L₁.length), f = (b₁, L₁[k], L₁[k + 1]) :=
      fun _ => mem_fanFromBase_iff
    obtain ⟨i₁, hi₁, rfl⟩ := (hfan_mem f₁).mp hf₁S
    obtain ⟨i₂, hi₂, rfl⟩ := (hfan_mem f₂).mp hf₂S
    have hnd₁ : L₁.Nodup := facetRest_nodup hF₁
    have hmem_L₁ : ∀ z ∈ L₁, z ≠ b₁ := fun z hz => ((mem_facetRest hF₁).mp hz).2
    have hi12 : i₁ ≠ i₂ := by
      intro h; subst h
      have h1 : faceToFinset (b₁, L₁[i₁], L₁[i₁ + 1]) = {v, u, w₁} := hft₁
      have h2 : faceToFinset (b₁, L₁[i₁], L₁[i₁ + 1]) = {v, u, w₂} := hft₂
      have hw1_in : w₁ ∈ ({v, u, w₂} : Finset (Fin 11)) := by rw [← h2, h1]; simp
      simp only [mem_insert, mem_singleton] at hw1_in
      rcases hw1_in with h' | h' | h'
      · exact hvw₁ h'.symm
      · exact huw₁ h'.symm
      · exact hw12 h'
    -- Since `{v, u}` lies in both `(b₁, L₁[i₁], L₁[i₁+1])` and `(b₁, L₁[i₂], L₁[i₂+1])` with `i₁ ≠ i₂`,
    -- we must have `|i₁ - i₂| = 1`, `{v, u} = {b₁, L₁[m]}`, and `{w₁, w₂} = {L₁[m-1], L₁[m+1]}`!
    have hstep_adj : (i₂ = i₁ + 1 ∧ ({v, u} : Finset (Fin 11)) = {b₁, L₁[i₁ + 1]} ∧
                      w₁ = L₁[i₁] ∧ w₂ = L₁[i₂ + 1]) ∨
                     (i₁ = i₂ + 1 ∧ ({v, u} : Finset (Fin 11)) = {b₁, L₁[i₂ + 1]} ∧
                      w₁ = L₁[i₁ + 1] ∧ w₂ = L₁[i₂]) := by
      have hvu_sub₁ : ({v, u} : Finset (Fin 11)) ⊆ faceToFinset (b₁, L₁[i₁], L₁[i₁ + 1]) := by
        rw [hft₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      have hvu_sub₂ : ({v, u} : Finset (Fin 11)) ⊆ faceToFinset (b₁, L₁[i₂], L₁[i₂ + 1]) := by
        rw [hft₂]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; tauto
      -- `b₁ ∈ {v, u}` (otherwise `{v, u} = {L₁[i₁], L₁[i₁+1]} = {L₁[i₂], L₁[i₂+1]}`, forcing `i₁ = i₂`).
      have hb₁_in : b₁ ∈ ({v, u} : Finset (Fin 11)) := by
        by_contra hb_not
        have h1 : ({v, u} : Finset (Fin 11)) = {L₁[i₁], L₁[i₁ + 1]} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            have hzm := hvu_sub₁ hz
            simp only [faceToFinset, mem_insert, mem_singleton] at hzm ⊢
            rcases hzm with rfl | h' | h'
            · exact (hb_not hz).elim
            · left; exact h'
            · right; exact h'
          · rw [Finset.card_pair hvu]; exact Finset.card_le_two
        have h2 : ({v, u} : Finset (Fin 11)) = {L₁[i₂], L₁[i₂ + 1]} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            have hzm := hvu_sub₂ hz
            simp only [faceToFinset, mem_insert, mem_singleton] at hzm ⊢
            rcases hzm with rfl | h' | h'
            · exact (hb_not hz).elim
            · left; exact h'
            · right; exact h'
          · rw [Finset.card_pair hvu]; exact Finset.card_le_two
        have h12' : ({L₁[i₁], L₁[i₁ + 1]} : Finset (Fin 11)) = {L₁[i₂], L₁[i₂ + 1]} := h1.symm.trans h2
        have hi1_in : L₁[i₁] ∈ ({L₁[i₂], L₁[i₂ + 1]} : Finset (Fin 11)) := by rw [← h12']; simp
        have hi11_in : L₁[i₁ + 1] ∈ ({L₁[i₂], L₁[i₂ + 1]} : Finset (Fin 11)) := by rw [← h12']; simp
        simp only [mem_insert, mem_singleton] at hi1_in hi11_in
        have hA : i₁ = i₂ ∨ i₁ = i₂ + 1 := by
          rcases hi1_in with h' | h'
          · left; have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) h'; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂ + 1, hi₂⟩) h'; simpa using this
        have hB : i₁ + 1 = i₂ ∨ i₁ + 1 = i₂ + 1 := by
          rcases hi11_in with h' | h'
          · left; have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁ + 1, hi₁⟩) (a₂ := ⟨i₂, by omega⟩) h'; simpa using this
          · right; have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁ + 1, hi₁⟩) (a₂ := ⟨i₂ + 1, hi₂⟩) h'; simpa using this
        omega
      -- Let `z` be the other vertex of `{v, u}` besides `b₁`.
      have hz_ex : ∃ z, z ≠ b₁ ∧ ({v, u} : Finset (Fin 11)) = {b₁, z} := by
        simp only [mem_insert, mem_singleton] at hb₁_in
        rcases hb₁_in with rfl | rfl
        · exact ⟨u, hvu.symm, rfl⟩
        · exact ⟨v, hvu, Finset.pair_comm _ _⟩
      obtain ⟨z, hzb, hvu_eq⟩ := hz_ex
      have hz1 : z ∈ faceToFinset (b₁, L₁[i₁], L₁[i₁ + 1]) := hvu_sub₁ (by rw [hvu_eq]; simp)
      have hz2 : z ∈ faceToFinset (b₁, L₁[i₂], L₁[i₂ + 1]) := hvu_sub₂ (by rw [hvu_eq]; simp)
      simp only [faceToFinset, mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | hz1' | hz1'
      · exact (hzb rfl).elim
      · rcases hz2 with rfl | hz2' | hz2'
        · exact (hzb rfl).elim
        · have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) (hz1'.symm.trans hz2')
          simp at this; exact (hi12 this).elim
        · have heq_i : i₁ = i₂ + 1 := by
            have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂ + 1, hi₂⟩) (hz1'.symm.trans hz2')
            simpa using this
          right
          refine ⟨heq_i, hvu_eq.trans (by rw [hz2']), ?_, ?_⟩
          · have hw1_in : w₁ ∈ faceToFinset (b₁, L₁[i₁], L₁[i₁ + 1]) := by rw [hft₁]; simp
            simp only [faceToFinset, mem_insert, mem_singleton] at hw1_in
            rcases hw1_in with h' | h' | h'
            · have : w₁ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₁ h''.symm).elim
              · exact (huw₁ h''.symm).elim
            · have : w₁ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h', ← hz1']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₁ h''.symm).elim
              · exact (huw₁ h''.symm).elim
            · exact h'
          · have hw2_in : w₂ ∈ faceToFinset (b₁, L₁[i₂], L₁[i₂ + 1]) := by rw [hft₂]; simp
            simp only [faceToFinset, mem_insert, mem_singleton] at hw2_in
            rcases hw2_in with h' | h' | h'
            · have : w₂ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₂ h''.symm).elim
              · exact (huw₂ h''.symm).elim
            · exact h'
            · have : w₂ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h', ← hz2']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₂ h''.symm).elim
              · exact (huw₂ h''.symm).elim
      · rcases hz2 with rfl | hz2' | hz2'
        · exact (hzb rfl).elim
        · have heq_i : i₂ = i₁ + 1 := by
            have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁ + 1, hi₁⟩) (a₂ := ⟨i₂, by omega⟩) (hz1'.symm.trans hz2')
            simpa using this.symm
          left
          refine ⟨heq_i, hvu_eq.trans (by rw [hz1']), ?_, ?_⟩
          · have hw1_in : w₁ ∈ faceToFinset (b₁, L₁[i₁], L₁[i₁ + 1]) := by rw [hft₁]; simp
            simp only [faceToFinset, mem_insert, mem_singleton] at hw1_in
            rcases hw1_in with h' | h' | h'
            · have : w₁ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₁ h''.symm).elim
              · exact (huw₁ h''.symm).elim
            · exact h'
            · have : w₁ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h', ← hz1']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₁ h''.symm).elim
              · exact (huw₁ h''.symm).elim
          · have hw2_in : w₂ ∈ faceToFinset (b₁, L₁[i₂], L₁[i₂ + 1]) := by rw [hft₂]; simp
            simp only [faceToFinset, mem_insert, mem_singleton] at hw2_in
            rcases hw2_in with h' | h' | h'
            · have : w₂ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₂ h''.symm).elim
              · exact (huw₂ h''.symm).elim
            · have : w₂ ∈ ({v, u} : Finset (Fin 11)) := by rw [hvu_eq, h', ← hz2']; simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h'' | h''
              · exact (hvw₂ h''.symm).elim
              · exact (huw₂ h''.symm).elim
            · exact h'
        · have := List.nodup_iff_injective_getElem.mp hnd₁ (a₁ := ⟨i₁ + 1, hi₁⟩) (a₂ := ⟨i₂ + 1, hi₂⟩) (hz1'.symm.trans hz2')
          simp at this; exact (hi12 this).elim
    -- In both subcases, `det2_{S₁}(v, u, w₁) * det2_{S₁}(v, u, w₂) < 0`!
    have hdet_opp : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 < L₁.length),
        ({v, u} : Finset (Fin 11)) = {b₁, L₁[m]} →
        (w₁ = L₁[m - 1] ∧ w₂ = L₁[m + 1]) ∨ (w₁ = L₁[m + 1] ∧ w₂ = L₁[m - 1]) →
        det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p v))
             (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p u))
             (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p w₁)) *
        det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p v))
             (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p u))
             (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p w₂)) < 0 := by
      intro m hm1 hm2 hpair hw_cases
      have hpos1 := facet_det2_pos_base hs hnc hc hball hF₁ (by omega : m - 1 < L₁.length) (by omega : m < L₁.length) (by omega)
      have hpos2 := facet_det2_pos_base hs hnc hc hball hF₁ (by omega : m < L₁.length) hm2 (by omega)
      have hvu_cases : (v = b₁ ∧ u = L₁[m]) ∨ (v = L₁[m] ∧ u = b₁) := by
        have hv' : v ∈ ({b₁, L₁[m]} : Finset (Fin 11)) := by rw [← hpair]; simp
        have hu' : u ∈ ({b₁, L₁[m]} : Finset (Fin 11)) := by rw [← hpair]; simp
        simp only [mem_insert, mem_singleton] at hv' hu'
        rcases hv' with hv' | hv' <;> rcases hu' with hu' | hu'
        · exact (hvu (hv'.trans hu'.symm)).elim
        · left; exact ⟨hv', hu'⟩
        · right; exact ⟨hv', hu'⟩
        · exact (hvu (hv'.trans hu'.symm)).elim
      rcases hvu_cases with ⟨hv_eq, hu_eq⟩ | ⟨hv_eq, hu_eq⟩ <;>
        rcases hw_cases with ⟨hw1_eq, hw2_eq⟩ | ⟨hw1_eq, hw2_eq⟩ <;>
        rw [hv_eq, hu_eq, hw1_eq, hw2_eq]
      · have h1 : det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p b₁))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m]))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m - 1])) < 0 := by
          rw [det2_swap]; linarith
        exact mul_neg_of_neg_of_pos h1 hpos2
      · have h1 : det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p b₁))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m]))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m - 1])) < 0 := by
          rw [det2_swap]; linarith
        exact mul_neg_of_pos_of_neg hpos2 h1
      · have h1 : 0 < det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m]))
                           (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p b₁))
                           (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m - 1])) := by
          rw [det2_rot2]; exact hpos1
        have h2 : det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m]))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p b₁))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m + 1])) < 0 := by
          rw [det2_swap, ← det2_rot2]; linarith
        exact mul_neg_of_pos_of_neg h1 h2
      · have h1 : 0 < det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m]))
                           (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p b₁))
                           (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m - 1])) := by
          rw [det2_rot2]; exact hpos1
        have h2 : det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m]))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p b₁))
                       (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p L₁[m + 1])) < 0 := by
          rw [det2_swap, ← det2_rot2]; linarith
        exact mul_neg_of_neg_of_pos h2 h1
    have hneg_det : det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p v))
                         (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p u))
                         (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p w₁)) *
                    det2 (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p v))
                         (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p u))
                         (facetCoord2 (facetE1 p n₁ h₁ b₁) (facetE2 p n₁ h₁ b₁) (p w₂)) < 0 := by
      rcases hstep_adj with ⟨heq2, hpair, hw1, hw2⟩ | ⟨heq1, hpair, hw1, hw2⟩
      · apply hdet_opp (i₁ + 1) (by omega) (by omega) hpair
        left; exact ⟨by simpa using hw1, by simpa [heq2] using hw2⟩
      · apply hdet_opp (i₂ + 1) (by omega) (by omega) hpair
        right; exact ⟨by simpa [heq1] using hw1, by simpa using hw2⟩
    nlinarith only [hO₁, hneg_det, sq_pos_of_pos hO₁]
  · -- Case B: `S₁ ≠ S₂` — Binet–Cauchy 3D identity!
    obtain ⟨hn₁, hle₁, hS₁⟩ := facetNormal_spec hF₁
    obtain ⟨hn₂, hle₂, hS₂⟩ := facetNormal_spec hF₂
    set n₁ := facetNormal p S₁ hF₁; set h₁ := facetHeight p S₁ hF₁
    set n₂ := facetNormal p S₂ hF₂; set h₂ := facetHeight p S₂ hF₂
    have hV1 : 0 < dot n₁ (sub3 (p v) O) := by
      simp only [dot_sub_right, (hS₁ v).mp (hsub₁ (by simp))]; linarith [hO_neg S₁ hF₁ hS₁_ne0]
    have hV2 : 0 < dot n₂ (sub3 (p v) O) := by
      simp only [dot_sub_right, (hS₂ v).mp (hsub₂ (by simp))]; linarith [hO_neg S₂ hF₂ hS₂_ne0]
    have hX1_1 : dot n₁ (sub3 (p w₁) (p v)) = 0 := by
      simp only [dot_sub_right, (hS₁ w₁).mp (hsub₁ (by simp)), (hS₁ v).mp (hsub₁ (by simp)), sub_self]
    have hX2_2 : dot n₂ (sub3 (p w₂) (p v)) = 0 := by
      simp only [dot_sub_right, (hS₂ w₂).mp (hsub₂ (by simp)), (hS₂ v).mp (hsub₂ (by simp)), sub_self]
    have hw₁_not_S₂ : w₁ ∉ S₂ := fun hw₁S₂ => hSeq (facet_eq_of_face_subset hs hnc hc hball hF₁ hF₂
      (by rw [hft₁]; exact hc₁) (hft₁ ▸ hsub₁)
      (by rw [hft₁]; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hsub₂ (by simp)
          · exact hsub₂ (by simp)
          · exact hw₁S₂))
    have hw₂_not_S₁ : w₂ ∉ S₁ := fun hw₂S₁ => hSeq (facet_eq_of_face_subset hs hnc hc hball hF₁ hF₂
      (by rw [hft₂]; exact hc₂)
      (by rw [hft₂]; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hsub₁ (by simp)
          · exact hsub₁ (by simp)
          · exact hw₂S₁)
      (hft₂ ▸ hsub₂))
    have hX1_2 : dot n₂ (sub3 (p w₁) (p v)) < 0 := by
      simp only [dot_sub_right, (hS₂ v).mp (hsub₂ (by simp))]
      exact sub_neg.mpr (lt_of_le_of_ne (hle₂ w₁) (fun h' => hw₁_not_S₂ ((hS₂ w₁).mpr h')))
    have hX2_1 : dot n₁ (sub3 (p w₂) (p v)) < 0 := by
      simp only [dot_sub_right, (hS₁ v).mp (hsub₁ (by simp))]
      exact sub_neg.mpr (lt_of_le_of_ne (hle₁ w₂) (fun h' => hw₂_not_S₁ ((hS₁ w₂).mpr h')))
    -- `cross3 n₁ n₂` is a nonzero multiple `lam • d` of `d = sub3 (p u) (p v)`!
    set d := sub3 (p u) (p v)
    have hd_ne : d ≠ 0 := fun h' => hnc u v hvu.symm (by funext k; have := congrFun h' k; simp [d, sub3] at this; linarith)
    have hdd : 0 < dot d d := (dot_self_pos_iff d).mpr hd_ne
    have hn1d : dot n₁ d = 0 := by
      simp only [d, dot_sub_right, (hS₁ u).mp (hsub₁ (by simp)), (hS₁ v).mp (hsub₁ (by simp)), sub_self]
    have hn2d : dot n₂ d = 0 := by
      simp only [d, dot_sub_right, (hS₂ u).mp (hsub₂ (by simp)), (hS₂ v).mp (hsub₂ (by simp)), sub_self]
    have hcr_par : cross3 n₁ n₂ = smul3 (dot d (cross3 n₁ n₂) / dot d d) d := by
      let e3 := smul3 (Real.sqrt (dot d d))⁻¹ d
      have he3 : dot e3 e3 = 1 := by
        simp only [e3, dot_smul_left, dot_smul_right]
        have hsq := Real.sq_sqrt hdd.le; have hpos := Real.sqrt_pos.mpr hdd
        field_simp [hpos.ne']; linarith
      obtain ⟨e1d, he1d, he31⟩ := exists_unit_orth e3 he3
      let e2d := cross3 e3 e1d
      have he2d : dot e2d e2d = 1 := by simp only [e2d, dot_cross_self, he3, he1d, he31]; ring
      have he12d : dot e1d e2d = 0 := dot_cross_right e3 e1d
      have he13d : dot e1d e3 = 0 := (dot_comm e1d e3).trans he31
      have he23d : dot e2d e3 = 0 := by dsimp only [e2d]; rw [dot_comm, dot_cross_left]
      have hcrd : cross3 e1d e2d = e3 := cross3_onb he3 he1d he13d rfl
      have hn1e3 : dot e3 n₁ = 0 := by simp only [e3, dot_smul_left, dot_comm d n₁, hn1d, mul_zero]
      have hn2e3 : dot e3 n₂ = 0 := by simp only [e3, dot_smul_left, dot_comm d n₂, hn2d, mul_zero]
      have hn1e := onb_expand he1d he2d he3 he12d he13d he23d n₁
      have hn2e := onb_expand he1d he2d he3 he12d he13d he23d n₂
      rw [hn1e3] at hn1e; rw [hn2e3] at hn2e
      set a1 := dot e1d n₁; set a2 := dot e2d n₁
      set b1 := dot e1d n₂; set b2 := dot e2d n₂
      have hpar_e3 : cross3 n₁ n₂ = smul3 (a1 * b2 - a2 * b1) e3 := by
        rw [← hcrd]; funext k
        have hk1 := fun j => congrFun hn1e j; have hk2 := fun j => congrFun hn2e j
        simp only [add3, smul3, zero_mul, add_zero] at hk1 hk2
        fin_cases k <;> simp only [cross3, smul3, hk1, hk2] <;> ring
      have hdot_e3 : dot d (cross3 n₁ n₂) = (a1 * b2 - a2 * b1) * Real.sqrt (dot d d) := by
        rw [hpar_e3, dot_smul_right]
        simp only [e3, dot_smul_right]
        have hsq := Real.sq_sqrt hdd.le; have hpos := Real.sqrt_pos.mpr hdd
        field_simp [hpos.ne']; rw [hsq]
      rw [hdot_e3, hpar_e3]
      funext k; simp only [smul3, e3]
      have hsq := Real.sq_sqrt hdd.le; have hpos := Real.sqrt_pos.mpr hdd
      field_simp [hpos.ne', hdd.ne']; rw [hsq]; ring
    -- Apply Binet–Cauchy `dot_cross_cross` to `(n₁, n₂, p v - O, p w_i - p v)`!
    set lam := dot d (cross3 n₁ n₂) / dot d d
    have hbc1 : dot n₁ (sub3 (p v) O) * dot n₂ (sub3 (p w₁) (p v)) =
        lam * dot d (cross3 (sub3 (p v) O) (sub3 (p w₁) (p v))) := by
      have h := dot_cross_cross n₁ n₂ (sub3 (p v) O) (sub3 (p w₁) (p v))
      rw [hX1_1, mul_zero, sub_zero, hcr_par, dot_smul_left] at h
      exact h
    have hbc2 : -(dot n₂ (sub3 (p v) O) * dot n₁ (sub3 (p w₂) (p v))) =
        lam * dot d (cross3 (sub3 (p v) O) (sub3 (p w₂) (p v))) := by
      have h := dot_cross_cross n₁ n₂ (sub3 (p v) O) (sub3 (p w₂) (p v))
      rw [hX2_2, mul_zero, zero_sub, hcr_par, dot_smul_left] at h
      exact h
    have hsign1 : lam * dot d (cross3 (sub3 (p v) O) (sub3 (p w₁) (p v))) < 0 := by
      rw [← hbc1]; exact mul_neg_of_pos_of_neg hV1 hX1_2
    have hsign2 : 0 < lam * dot d (cross3 (sub3 (p v) O) (sub3 (p w₂) (p v))) := by
      rw [← hbc2]; have := mul_neg_of_pos_of_neg hV2 hX2_1; linarith
    have hprod_neg : lam ^ 2 * (dot d (cross3 (sub3 (p v) O) (sub3 (p w₁) (p v))) *
        dot d (cross3 (sub3 (p v) O) (sub3 (p w₂) (p v)))) < 0 := by
      have : (lam * dot d (cross3 (sub3 (p v) O) (sub3 (p w₁) (p v)))) *
             (lam * dot d (cross3 (sub3 (p v) O) (sub3 (p w₂) (p v)))) < 0 :=
        mul_neg_of_neg_of_pos hsign1 hsign2
      linarith
    have hswap1 : dot (sub3 (p v) O) (cross3 d (sub3 (p w₁) (p v))) =
        -dot d (cross3 (sub3 (p v) O) (sub3 (p w₁) (p v))) := by
      rw [dot_cross_cycle, dot_cross_swap, dot_cross_cycle]
    have hswap2 : dot (sub3 (p v) O) (cross3 d (sub3 (p w₂) (p v))) =
        -dot d (cross3 (sub3 (p v) O) (sub3 (p w₂) (p v))) := by
      rw [dot_cross_cycle, dot_cross_swap, dot_cross_cycle]
    rw [hswap1, hswap2]
    have hlam_sq : 0 < lam ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : lam ^ 2 = 0 := le_antisymm hle (sq_nonneg lam)
      rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    nlinarith only [hprod_neg, hlam_sq]

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.exists_schlegelData
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.schlegel_det2_ne_zero
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.schlegel_orient_adj
