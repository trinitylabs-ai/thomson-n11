import census_bridge.triangulation.TrackB.ExtremeVertices
import census_bridge.HullSupportSites
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Track B, Step 2: Facets of `hull p`, Stereographic Fan Triangulation, and `BoundaryMesh`

Given `p : Configuration 11` on `S²` with `NoCollisions p` and `closedBall 0 c ⊆ hull p` (`0 < c`):
1. Defines 3D cross product `cross3` and basic orthogonal-frame helpers.
2. Proves the universal supporting-plane tilt lemma `tilt_supporting_plane`.
3. Defines exposed 2D facets `IsFacet p S`, proves normal uniqueness (`facet_normal_unique`),
   and proves `0 < h < 1` for every facet.
4. Parameterizes each facet's vertices on its circle via stereographic projection from `v₀ = S.min'`,
   producing a deterministic cyclic order `facetCycle p S` and fan triangulation `facetFan p S`.
5. Collects `hullFaces p : List Face` and proves:
   - `hullFaces_nodup`: `((hullFaces p).map faceToFinset).Nodup`
   - `hullFaces_all_triangles`: every face in `listToTriangulation (hullFaces p)` has card 3
   - `hullFaces_boundaryMesh`: `BoundaryMesh p (hullFaces p)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

/-! ### 1. Elementary 3D vector operations (`Dir := Fin 3 → ℝ`) -/

def add3 (x y : Dir) : Dir := fun k => x k + y k
def sub3 (x y : Dir) : Dir := fun k => x k - y k
def smul3 (a : ℝ) (x : Dir) : Dir := fun k => a * x k

def cross3 (x y : Dir) : Dir := fun k =>
  match k with
  | ⟨0, _⟩ => x 1 * y 2 - x 2 * y 1
  | ⟨1, _⟩ => x 2 * y 0 - x 0 * y 2
  | ⟨2, _⟩ => x 0 * y 1 - x 1 * y 0

lemma dot_add_right (x y z : Dir) : dot x (add3 y z) = dot x y + dot x z := by
  simp only [dot, add3, Fin.sum_univ_three]; ring

lemma dot_sub_right (x y z : Dir) : dot x (sub3 y z) = dot x y - dot x z := by
  simp only [dot, sub3, Fin.sum_univ_three]; ring

lemma dot_add_left (x y z : Dir) : dot (add3 x y) z = dot x z + dot y z := by
  simp only [dot, add3, Fin.sum_univ_three]; ring

lemma dot_sub_left (x y z : Dir) : dot (sub3 x y) z = dot x z - dot y z := by
  simp only [dot, sub3, Fin.sum_univ_three]; ring

lemma dot_smul_left (a : ℝ) (x y : Dir) : dot (smul3 a x) y = a * dot x y := by
  simp only [dot, smul3, Fin.sum_univ_three]; ring

lemma dot_smul_right (a : ℝ) (x y : Dir) : dot x (smul3 a y) = a * dot x y := by
  simp only [dot, smul3, Fin.sum_univ_three]; ring

lemma dot_self_nonneg (x : Dir) : 0 ≤ dot x x := by
  simp only [dot, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma dot_self_eq_zero_iff (x : Dir) : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    simp only [dot, Fin.sum_univ_three] at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  · rintro rfl
    simp [dot]

lemma dot_self_pos_iff (x : Dir) : 0 < dot x x ↔ x ≠ 0 := by
  constructor
  · intro h hz; rw [hz] at h; simp [dot] at h
  · intro hne
    have hnn := dot_self_nonneg x
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exact (hne ((dot_self_eq_zero_iff x).mp heq.symm)).elim
    · exact hlt

lemma dot_cross_left (x y : Dir) : dot x (cross3 x y) = 0 := by
  simp only [dot, cross3, Fin.sum_univ_three]
  ring

lemma dot_cross_right (x y : Dir) : dot y (cross3 x y) = 0 := by
  simp only [dot, cross3, Fin.sum_univ_three]
  ring

lemma dot_cross_self (x y : Dir) :
    dot (cross3 x y) (cross3 x y) = dot x x * dot y y - (dot x y) ^ 2 := by
  simp only [dot, cross3, Fin.sum_univ_three]
  ring

lemma cross3_anticomm (x y : Dir) : cross3 y x = smul3 (-1) (cross3 x y) := by
  funext k
  fin_cases k <;> simp [cross3, smul3] <;> ring

lemma onb_expand {e₁ e₂ e₃ : Dir}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1) (h33 : dot e₃ e₃ = 1)
    (h12 : dot e₁ e₂ = 0) (h13 : dot e₁ e₃ = 0) (h23 : dot e₂ e₃ = 0)
    (x : Dir) :
    x = add3 (smul3 (dot e₁ x) e₁) (add3 (smul3 (dot e₂ x) e₂) (smul3 (dot e₃ x) e₃)) := by
  let r := sub3 x (add3 (smul3 (dot e₁ x) e₁) (add3 (smul3 (dot e₂ x) e₂) (smul3 (dot e₃ x) e₃)))
  have hr1 : dot e₁ r = 0 := by
    simp only [r, dot_sub_right, dot_add_right, dot_smul_right, h11, h12, h13]; ring
  have hr2 : dot e₂ r = 0 := by
    simp only [r, dot_sub_right, dot_add_right, dot_smul_right, dot_comm e₂ e₁, h12, h22, h23]; ring
  have hr3 : dot e₃ r = 0 := by
    simp only [r, dot_sub_right, dot_add_right, dot_smul_right, dot_comm e₃ e₁, dot_comm e₃ e₂,
      h13, h23, h33]; ring
  have hcr : dot (cross3 e₁ e₂) (cross3 e₁ e₂) = 1 := by
    rw [dot_cross_self, h11, h22, h12]; ring
  have hlag : ∀ v : Dir,
      (dot e₁ v) ^ 2 + (dot e₂ v) ^ 2 + (dot (cross3 e₁ e₂) v) ^ 2 = dot v v := by
    intro v
    have hid : ∀ a b : Dir,
        (dot a a * dot b b - (dot a b) ^ 2) * dot v v =
        dot b b * (dot a v) ^ 2 + dot a a * (dot b v) ^ 2 - 2 * dot a b * dot a v * dot b v +
        (dot (cross3 a b) v) ^ 2 := by
      intro a b
      simp only [dot, cross3, Fin.sum_univ_three]
      ring
    have h := hid e₁ e₂
    rw [h11, h22, h12] at h
    linarith
  have he3_sq : (dot (cross3 e₁ e₂) e₃) ^ 2 = 1 := by
    have h := hlag e₃
    rw [h13, h23, h33] at h
    linarith
  have hcr_r : dot (cross3 e₁ e₂) r = 0 := by
    let s := dot (cross3 e₁ e₂) e₃
    have hdiff : dot (sub3 (cross3 e₁ e₂) (smul3 s e₃)) (sub3 (cross3 e₁ e₂) (smul3 s e₃)) = 0 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hcr, h33,
        dot_comm e₃ (cross3 e₁ e₂)]
      dsimp [s]
      nlinarith
    have heq := (dot_self_eq_zero_iff _).mp hdiff
    have hce : cross3 e₁ e₂ = smul3 s e₃ := by
      funext k
      have hk := congrFun heq k
      simp only [sub3, smul3, Pi.zero_apply] at hk ⊢
      linarith
    rw [hce, dot_smul_left, hr3, mul_zero]
  have hr_zero : dot r r = 0 := by
    have h := hlag r
    rw [hr1, hr2, hcr_r] at h
    linarith
  have hr0 := (dot_self_eq_zero_iff r).mp hr_zero
  funext k
  have hk := congrFun hr0 k
  simp only [r, sub3, Pi.zero_apply] at hk
  linarith

lemma onb_dot {e₁ e₂ e₃ : Dir}
    (h11 : dot e₁ e₁ = 1) (h22 : dot e₂ e₂ = 1) (h33 : dot e₃ e₃ = 1)
    (h12 : dot e₁ e₂ = 0) (h13 : dot e₁ e₃ = 0) (h23 : dot e₂ e₃ = 0)
    (x y : Dir) :
    dot x y = dot e₁ x * dot e₁ y + dot e₂ x * dot e₂ y + dot e₃ x * dot e₃ y := by
  conv_lhs => rw [onb_expand h11 h22 h33 h12 h13 h23 y]
  simp only [dot_add_right, dot_smul_right, dot_comm x e₁, dot_comm x e₂, dot_comm x e₃]
  ring

/-- Given any unit vector `n`, construct a unit vector `u` orthogonal to `n`. -/
lemma exists_unit_orth (n : Dir) (hn : dot n n = 1) :
    ∃ u : Dir, dot u u = 1 ∧ dot n u = 0 := by
  have hnotall : ∃ k : Fin 3, (n k) ^ 2 < 1 := by
    by_contra h
    push Not at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [dot, Fin.sum_univ_three] at hn
    nlinarith
  obtain ⟨k, hk⟩ := hnotall
  let ek : Dir := fun j => if j = k then 1 else 0
  have hek : dot ek ek = 1 := by
    fin_cases k <;> simp [ek, dot]
  have hnek : dot n ek = n k := by
    fin_cases k <;> simp [ek, dot]
  let w := sub3 ek (smul3 (n k) n)
  have hnw : dot n w = 0 := by
    simp only [w, dot_sub_right, dot_smul_right, hnek, hn]; ring
  have hww : dot w w = 1 - (n k) ^ 2 := by
    simp only [w, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hek, hn,
      dot_comm ek n, hnek]
    ring
  have hpos : 0 < dot w w := by linarith
  let s := Real.sqrt (dot w w)
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  refine ⟨smul3 s⁻¹ w, ?_, ?_⟩
  · simp only [dot_smul_left, dot_smul_right]
    have hsq : s ^ 2 = dot w w := Real.sq_sqrt hpos.le
    field_simp [hs.ne']
    linarith
  · simp only [dot_smul_right, hnw, mul_zero]

/-! ### 2. Supporting-plane tilt lemma (gift-wrapping rotation) -/

/-- Given a supporting unit normal `n` with contact set `A = {i | dot n (p i) = h}` (`A ≠ univ`),
`a ∈ A`, and a unit vector `u ⊥ n` with `∀ i ∈ A, dot u (p i) ≤ dot u (p a)`,
tilting `n` toward `u` to the critical angle `α* = max_{j ∉ A} dot u (p j - p a) / dot n (p a - p j)`
produces a new supporting unit normal `n'` whose contact set `A'` keeps `{i ∈ A | dot u (p i) = dot u (p a)}`,
drops `{i ∈ A | dot u (p i) < dot u (p a)}`, and adds at least one `j* ∉ A`. -/
theorem tilt_supporting_plane {p : Configuration 11}
    {n u : Dir} (hn : dot n n = 1) (hu : dot u u = 1) (hnu : dot n u = 0)
    {h : ℝ} (hle : ∀ i : Fin 11, dot n (p i) ≤ h)
    {A : Finset (Fin 11)} (hA : ∀ i, i ∈ A ↔ dot n (p i) = h)
    {a : Fin 11} (ha : a ∈ A)
    (huA : ∀ i ∈ A, dot u (p i) ≤ dot u (p a))
    (hcompl : (Finset.univ \ A).Nonempty) :
    ∃ (α : ℝ) (n' : Dir),
      n' = smul3 (Real.sqrt (α ^ 2 + 1))⁻¹ (add3 (smul3 α n) u) ∧
      dot n' n' = 1 ∧
      (∀ i : Fin 11, dot n' (p i) ≤ dot n' (p a)) ∧
      (∀ i ∈ A, dot u (p i) = dot u (p a) → dot n' (p i) = dot n' (p a)) ∧
      (∀ i ∈ A, dot u (p i) < dot u (p a) → dot n' (p i) < dot n' (p a)) ∧
      (∃ j ∈ Finset.univ \ A, dot n' (p j) = dot n' (p a)) := by
  let S_out := Finset.univ \ A
  let ratio : Fin 11 → ℝ := fun j => (dot u (p j) - dot u (p a)) / (h - dot n (p j))
  have hpos_den : ∀ j ∈ S_out, 0 < h - dot n (p j) := by
    intro j hj
    have hjA : j ∉ A := (mem_sdiff.mp hj).2
    have hne : dot n (p j) ≠ h := fun heq => hjA ((hA j).mpr heq)
    exact sub_pos.mpr (lt_of_le_of_ne (hle j) hne)
  obtain ⟨jstar, hjstar, hmax⟩ := Finset.exists_max_image S_out ratio hcompl
  let α := ratio jstar
  let s := Real.sqrt (α ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let w := add3 (smul3 α n) u
  let n' := smul3 s⁻¹ w
  have hww : dot w w = α ^ 2 + 1 := by
    simp only [w, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, hn, hu, hnu,
      dot_comm u n]
    ring
  have hn' : dot n' n' = 1 := by
    simp only [n', dot_smul_left, dot_smul_right, hww]
    have hsq : s ^ 2 = α ^ 2 + 1 := Real.sq_sqrt (by positivity)
    field_simp [hs_pos.ne']
    linarith
  have hna : dot n (p a) = h := (hA a).mp ha
  have hdiff : ∀ i : Fin 11,
      dot w (p i) - dot w (p a) = α * (dot n (p i) - h) + (dot u (p i) - dot u (p a)) := by
    intro i
    simp only [w, dot_add_left, dot_smul_left, hna]
    ring
  have hle_w : ∀ i : Fin 11, dot w (p i) ≤ dot w (p a) := by
    intro i
    by_cases hi : i ∈ A
    · have hni : dot n (p i) = h := (hA i).mp hi
      have hui : dot u (p i) ≤ dot u (p a) := huA i hi
      have hd := hdiff i
      rw [hni] at hd
      linarith
    · have hi_out : i ∈ S_out := mem_sdiff.mpr ⟨mem_univ i, hi⟩
      have hden : 0 < h - dot n (p i) := hpos_den i hi_out
      have hri : ratio i ≤ α := hmax i hi_out
      have hmul : dot u (p i) - dot u (p a) ≤ α * (h - dot n (p i)) :=
        (div_le_iff₀ hden).mp hri
      linarith [hdiff i]
  refine ⟨α, n', rfl, hn', ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [n', dot_smul_left]
    exact mul_le_mul_of_nonneg_left (hle_w i) (inv_nonneg.mpr hs_pos.le)
  · intro i hi hui
    have hni : dot n (p i) = h := (hA i).mp hi
    have hd := hdiff i
    rw [hni, hui] at hd
    simp only [n', dot_smul_left]
    congr 1
    linarith
  · intro i hi hui
    have hni : dot n (p i) = h := (hA i).mp hi
    have hd := hdiff i
    rw [hni] at hd
    simp only [n', dot_smul_left]
    apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hs_pos)
    linarith
  · refine ⟨jstar, hjstar, ?_⟩
    have hden : 0 < h - dot n (p jstar) := hpos_den jstar hjstar
    have heq : α * (h - dot n (p jstar)) = dot u (p jstar) - dot u (p a) :=
      div_mul_cancel₀ _ hden.ne'
    simp only [n', dot_smul_left]
    congr 1
    linarith [hdiff jstar]

/-! ### 3. Facets of `hull p` and normal uniqueness -/

/-- A subset `S : Finset (Fin 11)` is an exposed 2D facet of `hull p`. -/
def IsFacet (p : Configuration 11) (S : Finset (Fin 11)) : Prop :=
  3 ≤ S.card ∧
  ∃ (n : Dir) (h : ℝ),
    dot n n = 1 ∧
    (∀ i : Fin 11, dot n (p i) ≤ h) ∧
    (∀ i : Fin 11, i ∈ S ↔ dot n (p i) = h)

/-- Any two unit vectors orthogonal to the differences of 3 distinct unit points `p a, p b, p c`
are equal up to sign; if both have positive dot with `p a`, they are equal. -/
theorem normal_unique_of_three {p : Configuration 11}
    (hs : OnUnitSphere p) (hn : NoCollisions p)
    {a b c : Fin 11} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n₁ n₂ : Dir} (hn₁ : dot n₁ n₁ = 1) (hn₂ : dot n₂ n₂ = 1)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ha₁ : dot n₁ (p a) = h₁) (hb₁ : dot n₁ (p b) = h₁) (hc₁ : dot n₁ (p c) = h₁)
    (ha₂ : dot n₂ (p a) = h₂) (hb₂ : dot n₂ (p b) = h₂) (hc₂ : dot n₂ (p c) = h₂) :
    n₁ = n₂ ∧ h₁ = h₂ := by
  let u := sub3 (p b) (p a)
  let v := sub3 (p c) (p a)
  have hcr_ne : cross3 u v ≠ 0 := by
    intro hzero
    have hind := three_unit_affineIndependent
      (dot_self_eq_one hs a) (dot_self_eq_one hs b) (dot_self_eq_one hs c)
      (hn a b hab) (hn a c hac) (hn b c hbc)
    have hu_ne : u ≠ 0 := by
      intro h; apply hn a b hab; funext k
      have hk := congrFun h k; simp only [u, sub3, Pi.zero_apply] at hk; linarith
    have huu : 0 < dot u u := (dot_self_pos_iff u).mpr hu_ne
    have hcs : dot (cross3 u v) (cross3 u v) = 0 := by rw [hzero]; simp [dot]
    rw [dot_cross_self] at hcs
    let t := dot u v / dot u u
    have hdiff : dot (sub3 v (smul3 t u)) (sub3 v (smul3 t u)) = 0 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm v u]
      dsimp [t]
      field_simp [huu.ne']
      nlinarith
    have hv_eq : v = smul3 t u := by
      have h0 := (dot_self_eq_zero_iff _).mp hdiff
      funext k; have hk := congrFun h0 k; simp only [sub3, smul3, Pi.zero_apply] at hk ⊢; linarith
    rw [affineIndependent_iff] at hind
    let w : Fin 3 → ℝ := fun k => match k with | ⟨0, _⟩ => t - 1 | ⟨1, _⟩ => -t | ⟨2, _⟩ => 1
    have hw_sum : ∑ k : Fin 3, w k = 0 := by
      simp only [Fin.sum_univ_three, w]; ring
    have hw_vec : ∑ k : Fin 3, w k • (![(toLp 2 (p a) : E3), toLp 2 (p b), toLp 2 (p c)] k) = 0 := by
      ext k
      have hvk := congrFun hv_eq k
      simp only [v, u, sub3, smul3] at hvk
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      linarith
    have h2 := hind Finset.univ w hw_sum hw_vec 2 (Finset.mem_univ 2)
    simp [w] at h2
  have hparallel : ∀ n : Dir, dot n n = 1 → dot n u = 0 → dot n v = 0 →
      ∃ s : ℝ, s ^ 2 = 1 ∧ n = smul3 (s / Real.sqrt (dot (cross3 u v) (cross3 u v))) (cross3 u v) := by
    intro n hnn hnu hnv
    let cvec := cross3 u v
    have hcc : 0 < dot cvec cvec := (dot_self_pos_iff cvec).mpr hcr_ne
    let r := Real.sqrt (dot cvec cvec)
    have hr : 0 < r := Real.sqrt_pos.mpr hcc
    let e₃ := smul3 r⁻¹ cvec
    have he3 : dot e₃ e₃ = 1 := by
      simp only [e₃, dot_smul_left, dot_smul_right]
      have hsq : r ^ 2 = dot cvec cvec := Real.sq_sqrt hcc.le
      field_simp [hr.ne']; linarith
    have hu_ne : u ≠ 0 := by
      intro h; apply hcr_ne; rw [h]; funext k; fin_cases k <;> simp [cross3]
    have huu : 0 < dot u u := (dot_self_pos_iff u).mpr hu_ne
    let e₁ := smul3 (Real.sqrt (dot u u))⁻¹ u
    have he1 : dot e₁ e₁ = 1 := by
      simp only [e₁, dot_smul_left, dot_smul_right]
      have hsq : Real.sqrt (dot u u) ^ 2 = dot u u := Real.sq_sqrt huu.le
      have hpos := Real.sqrt_pos.mpr huu
      field_simp [hpos.ne']; linarith
    let v' := sub3 v (smul3 (dot e₁ v) e₁)
    have he1v' : dot e₁ v' = 0 := by
      simp only [v', dot_sub_right, dot_smul_right, he1]; ring
    have hv'v' : 0 < dot v' v' := by
      have hcr_pos : 0 < dot u u * dot v v - (dot u v) ^ 2 := by
        rw [← dot_cross_self]; exact hcc
      have heq : dot v' v' = dot v v - (dot e₁ v) ^ 2 := by
        simp only [v', dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, he1,
          dot_comm v e₁]; ring
      have he1v_sq : (dot e₁ v) ^ 2 = (dot u v) ^ 2 / dot u u := by
        simp only [e₁, dot_smul_left]
        have hsq : Real.sqrt (dot u u) ^ 2 = dot u u := Real.sq_sqrt huu.le
        have hpos := Real.sqrt_pos.mpr huu
        rw [mul_pow, inv_pow, hsq, div_eq_inv_mul]
      rw [heq, he1v_sq, sub_pos, div_lt_iff₀ huu]
      linarith
    let e₂ := smul3 (Real.sqrt (dot v' v'))⁻¹ v'
    have he2 : dot e₂ e₂ = 1 := by
      simp only [e₂, dot_smul_left, dot_smul_right]
      have hsq : Real.sqrt (dot v' v') ^ 2 = dot v' v' := Real.sq_sqrt hv'v'.le
      have hpos := Real.sqrt_pos.mpr hv'v'
      field_simp [hpos.ne']; linarith
    have h12 : dot e₁ e₂ = 0 := by simp only [e₂, dot_smul_right, he1v', mul_zero]
    have h13 : dot e₁ e₃ = 0 := by
      simp only [e₁, e₃, cvec, dot_smul_left, dot_smul_right, dot_cross_left, mul_zero]
    have h23 : dot e₂ e₃ = 0 := by
      simp only [e₂, e₃, cvec, v', dot_smul_left, dot_smul_right, dot_sub_left, dot_cross_right,
        e₁, dot_cross_left, mul_zero, sub_zero]
    have hne1 : dot e₁ n = 0 := by
      simp only [e₁, dot_smul_left, dot_comm u n, hnu, mul_zero]
    have hne2 : dot e₂ n = 0 := by
      simp only [e₂, v', dot_smul_left, dot_sub_left, dot_comm v n, hnv, hne1, mul_zero, sub_zero]
    have hexp := onb_expand he1 he2 he3 h12 h13 h23 n
    rw [hne1, hne2] at hexp
    have hdot_sq : (dot e₃ n) ^ 2 = 1 := by
      have hd := onb_dot he1 he2 he3 h12 h13 h23 n n
      rw [hnn, hne1, hne2] at hd
      nlinarith
    refine ⟨dot e₃ n, hdot_sq, ?_⟩
    funext k
    have hk := congrFun hexp k
    simp only [add3, smul3, e₃, cvec] at hk ⊢
    rw [hk]
    ring
  have hn1u : dot n₁ u = 0 := by simp only [u, dot_sub_right, ha₁, hb₁, sub_self]
  have hn1v : dot n₁ v = 0 := by simp only [v, dot_sub_right, ha₁, hc₁, sub_self]
  have hn2u : dot n₂ u = 0 := by simp only [u, dot_sub_right, ha₂, hb₂, sub_self]
  have hn2v : dot n₂ v = 0 := by simp only [v, dot_sub_right, ha₂, hc₂, sub_self]
  obtain ⟨s₁, hs₁, heq₁⟩ := hparallel n₁ hn₁ hn1u hn1v
  obtain ⟨s₂, hs₂, heq₂⟩ := hparallel n₂ hn₂ hn2u hn2v
  have hs_cases : s₁ = s₂ ∨ s₁ = -s₂ := by
    have : (s₁ - s₂) * (s₁ + s₂) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hs_cases with rfl | hneg
  · have hneq : n₁ = n₂ := by rw [heq₁, heq₂]
    exact ⟨hneq, by rw [← ha₁, ← ha₂, hneq]⟩
  · exfalso
    have hneg_vec : n₁ = smul3 (-1) n₂ := by
      rw [heq₁, heq₂, hneg]
      funext k; simp [smul3]; ring
    have : h₁ = -h₂ := by
      rw [← ha₁, hneg_vec, dot_smul_left, ha₂]; ring
    linarith

/-- Every facet has height `c ≤ h < 1`. -/
lemma facet_height_bounds {p : Configuration 11}
    (hs : OnUnitSphere p) (hn : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} {n : Dir} {h : ℝ}
    (hcard : 3 ≤ S.card) (hn_unit : dot n n = 1)
    (hle : ∀ i, dot n (p i) ≤ h) (hS : ∀ i, i ∈ S ↔ dot n (p i) = h) :
    c ≤ h ∧ h < 1 := by
  have hge : c ≤ h := support_height_pos_of_ball hc hball hn_unit hle
  have hlt : h < 1 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hna : dot n (p a) = h := (hS a).mp ha
    have hnb : dot n (p b) = h := (hS b).mp hb
    have hle1 : h ≤ 1 := by
      have : 0 ≤ dot (sub3 n (p a)) (sub3 n (p a)) := dot_self_nonneg _
      simp only [dot_sub_left, dot_sub_right, hn_unit, dot_self_eq_one hs a, dot_comm (p a) n,
        hna] at this
      linarith
    rcases eq_or_lt_of_le hle1 with rfl | hlt
    · exfalso
      have hna0 : dot (sub3 n (p a)) (sub3 n (p a)) = 0 := by
        simp only [dot_sub_left, dot_sub_right, hn_unit, dot_self_eq_one hs a, dot_comm (p a) n,
          hna]; ring
      have hnb0 : dot (sub3 n (p b)) (sub3 n (p b)) = 0 := by
        simp only [dot_sub_left, dot_sub_right, hn_unit, dot_self_eq_one hs b, dot_comm (p b) n,
          hnb]; ring
      have hpa : p a = n := by
        have h0 := (dot_self_eq_zero_iff _).mp hna0
        funext k; have hk := congrFun h0 k; simp only [sub3, Pi.zero_apply] at hk; linarith
      have hpb : p b = n := by
        have h0 := (dot_self_eq_zero_iff _).mp hnb0
        funext k; have hk := congrFun h0 k; simp only [sub3, Pi.zero_apply] at hk; linarith
      exact hn a b hab (hpa.trans hpb.symm)
    · exact hlt
  exact ⟨hge, hlt⟩

/-- Uniqueness of the unit outward normal and height of a facet. -/
theorem facet_normal_unique {p : Configuration 11}
    (hs : OnUnitSphere p) (hn : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hcard : 3 ≤ S.card)
    {n₁ n₂ : Dir} {h₁ h₂ : ℝ}
    (hn₁ : dot n₁ n₁ = 1) (hn₂ : dot n₂ n₂ = 1)
    (hle₁ : ∀ i, dot n₁ (p i) ≤ h₁) (hle₂ : ∀ i, dot n₂ (p i) ≤ h₂)
    (hS₁ : ∀ i, i ∈ S ↔ dot n₁ (p i) = h₁) (hS₂ : ∀ i, i ∈ S ↔ dot n₂ (p i) = h₂) :
    n₁ = n₂ ∧ h₁ = h₂ := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h2 : 1 ≤ (S \ {a, b}).card := by
    have hsub : ({a, b} : Finset (Fin 11)) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]
    omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {a, b}).card)
  have hc0S : c0 ∈ S := (mem_sdiff.mp hc0).1
  have hac : a ≠ c0 := fun h => (mem_sdiff.mp hc0).2 (by simp [h])
  have hbc : b ≠ c0 := fun h => (mem_sdiff.mp hc0).2 (by simp [h])
  have hh₁ := (facet_height_bounds hs hn hc hball hcard hn₁ hle₁ hS₁).1
  have hh₂ := (facet_height_bounds hs hn hc hball hcard hn₂ hle₂ hS₂).1
  exact normal_unique_of_three hs hn hab hac hbc hn₁ hn₂ (hc.trans_le hh₁) (hc.trans_le hh₂)
    ((hS₁ a).mp ha) ((hS₁ b).mp hb) ((hS₁ c0).mp hc0S)
    ((hS₂ a).mp ha) ((hS₂ b).mp hb) ((hS₂ c0).mp hc0S)

/-! ### 4. Stereographic cyclic ordering and fan triangulation of a single facet -/

/-- A 2D point on the circle `x² + y² = r²` (`r > 0`) other than `(r, 0)` has `r - x > 0`
and stereographic coordinate `t = y / (r - x)`. -/
lemma circle_stereo_coords {r x y : ℝ} (hr : 0 < r) (hcirc : x ^ 2 + y ^ 2 = r ^ 2)
    (hne : x ≠ r ∨ y ≠ 0) :
    0 < r - x ∧
    let t := y / (r - x)
    x = r * (t ^ 2 - 1) / (t ^ 2 + 1) ∧
    y = 2 * r * t / (t ^ 2 + 1) := by
  have hrx : 0 < r - x := by
    have hle : x ≤ r := by nlinarith
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exfalso
      have hy0 : y = 0 := by nlinarith
      rcases hne with h | h
      · exact h rfl
      · exact h hy0
    · linarith
  have hsum_sq : y ^ 2 + (r - x) ^ 2 = 2 * r * (r - x) := by nlinarith [hcirc]
  refine ⟨hrx, ?_, ?_⟩
  · have hden : (y / (r - x)) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hrx.ne', hden]
    nlinarith [hcirc]
  · have hden : (y / (r - x)) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hrx.ne', hden]
    linear_combination y * hsum_sq

/-- 2D cross product / signed area determinant `det(b - a, c - a)`. -/
def det2 (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Sign of `det2` from `(r, 0)` to two stereographic points `t_a, t_b`:
`det2 (r, 0) u_a u_b = (r - x_a)(r - x_b)(t_a - t_b)`. -/
lemma det2_from_base {r x₁ y₁ x₂ y₂ : ℝ} (hrx₁ : 0 < r - x₁) (hrx₂ : 0 < r - x₂) :
    det2 (r, 0) (x₁, y₁) (x₂, y₂) =
      (r - x₁) * (r - x₂) * (y₁ / (r - x₁) - y₂ / (r - x₂)) := by
  simp only [det2]
  field_simp [hrx₁.ne', hrx₂.ne']
  ring

/-- Sign of `det2` for three stereographic points on the circle:
`det2 u_a u_b u_c = 4 r² (t_a - t_b)(t_b - t_c)(t_a - t_c) / ((t_a²+1)(t_b²+1)(t_c²+1))`. -/
lemma det2_three_stereo {r t₁ t₂ t₃ : ℝ} :
    det2
      (r * (t₁ ^ 2 - 1) / (t₁ ^ 2 + 1), 2 * r * t₁ / (t₁ ^ 2 + 1))
      (r * (t₂ ^ 2 - 1) / (t₂ ^ 2 + 1), 2 * r * t₂ / (t₂ ^ 2 + 1))
      (r * (t₃ ^ 2 - 1) / (t₃ ^ 2 + 1), 2 * r * t₃ / (t₃ ^ 2 + 1)) =
    4 * r ^ 2 * (t₁ - t₂) * (t₂ - t₃) * (t₁ - t₃) /
      ((t₁ ^ 2 + 1) * (t₂ ^ 2 + 1) * (t₃ ^ 2 + 1)) := by
  have d1 : t₁ ^ 2 + 1 ≠ 0 := by positivity
  have d2 : t₂ ^ 2 + 1 ≠ 0 := by positivity
  have d3 : t₃ ^ 2 + 1 ≠ 0 := by positivity
  simp only [det2]
  field_simp [d1, d2, d3]
  ring

/-- Cyclic permutation invariance of `det2`. -/
lemma det2_cycle (a b c : ℝ × ℝ) : det2 b c a = det2 a b c := by
  simp only [det2]; ring

/-- Swap anti-symmetry of `det2`. -/
lemma det2_swap (a b c : ℝ × ℝ) : det2 a c b = -det2 a b c := by
  simp only [det2]; ring

/-- Given a facet `S` with normal `n` and height `h` (`0 < h < 1`), build the canonical
orthonormal frame `(e₁, e₂, n)` where `e₁` points from `h • n` toward `p v₀` (`v₀ = S.min'`). -/
noncomputable def facetE1 (p : Configuration 11) (n : Dir) (h : ℝ) (v₀ : Fin 11) : Dir :=
  smul3 (Real.sqrt (1 - h ^ 2))⁻¹ (sub3 (p v₀) (smul3 h n))

noncomputable def facetE2 (p : Configuration 11) (n : Dir) (h : ℝ) (v₀ : Fin 11) : Dir :=
  cross3 n (facetE1 p n h v₀)

lemma facetFrame_orthonormal {p : Configuration 11} (hs : OnUnitSphere p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    {v₀ : Fin 11} (hv₀ : dot n (p v₀) = h) :
    let e₁ := facetE1 p n h v₀
    let e₂ := facetE2 p n h v₀
    dot e₁ e₁ = 1 ∧ dot e₂ e₂ = 1 ∧ dot e₁ e₂ = 0 ∧ dot e₁ n = 0 ∧ dot e₂ n = 0 := by
  have hr2 : 0 < 1 - h ^ 2 := by nlinarith
  let r := Real.sqrt (1 - h ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq : r ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hr2.le
  have he1n : dot (facetE1 p n h v₀) n = 0 := by
    simp only [facetE1, dot_smul_left, dot_sub_left, dot_comm (p v₀) n, hv₀, hn]
    ring
  have he11 : dot (facetE1 p n h v₀) (facetE1 p n h v₀) = 1 := by
    simp only [facetE1, dot_smul_left, dot_smul_right, dot_sub_left, dot_sub_right,
      dot_self_eq_one hs v₀, hn, dot_comm (p v₀) n, hv₀]
    have hsq' : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hr2.le
    field_simp [hr.ne']
    nlinarith [hsq']
  have he22 : dot (facetE2 p n h v₀) (facetE2 p n h v₀) = 1 := by
    simp only [facetE2, dot_cross_self, hn, he11, dot_comm n (facetE1 p n h v₀), he1n]
    ring
  have he12 : dot (facetE1 p n h v₀) (facetE2 p n h v₀) = 0 :=
    dot_cross_right n (facetE1 p n h v₀)
  have he2n : dot (facetE2 p n h v₀) n = 0 := by
    rw [facetE2, dot_comm, dot_cross_left]
  exact ⟨he11, he22, he12, he1n, he2n⟩

/-- 2D coordinates of `x : Dir` in the facet frame `(e₁, e₂)`. -/
noncomputable def facetCoord2 (e₁ e₂ : Dir) (x : Dir) : ℝ × ℝ :=
  (dot e₁ x, dot e₂ x)

lemma facetCoord2_circle {p : Configuration 11} (hs : OnUnitSphere p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    {v₀ : Fin 11} (hv₀ : dot n (p v₀) = h) {i : Fin 11} (hi : dot n (p i) = h) :
    let e₁ := facetE1 p n h v₀
    let e₂ := facetE2 p n h v₀
    let r := Real.sqrt (1 - h ^ 2)
    (facetCoord2 e₁ e₂ (p i)).1 ^ 2 + (facetCoord2 e₁ e₂ (p i)).2 ^ 2 = r ^ 2 := by
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn hh hh1 hv₀
  have hd := onb_dot h11 h22 hn h12 h1n h2n (p i) (p i)
  rw [dot_self_eq_one hs i, hi] at hd
  have hr2 : 0 ≤ 1 - h ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hr2
  simp only [facetCoord2]
  nlinarith

lemma facetCoord2_base {p : Configuration 11} (hs : OnUnitSphere p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    {v₀ : Fin 11} (hv₀ : dot n (p v₀) = h) :
    let e₁ := facetE1 p n h v₀
    let e₂ := facetE2 p n h v₀
    let r := Real.sqrt (1 - h ^ 2)
    facetCoord2 e₁ e₂ (p v₀) = (r, 0) := by
  have hr2 : 0 < 1 - h ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hr2.le
  have hr : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr hr2
  obtain ⟨h11, _, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn hh hh1 hv₀
  ext
  · simp only [facetCoord2, facetE1, dot_smul_left, dot_sub_left, dot_self_eq_one hs v₀, hv₀]
    field_simp [hr.ne']
    nlinarith [hsq]
  · simp only [facetCoord2]
    have hpv : p v₀ = add3 (smul3 (Real.sqrt (1 - h ^ 2)) (facetE1 p n h v₀)) (smul3 h n) := by
      funext k
      simp only [add3, smul3, facetE1, sub3]
      field_simp [hr.ne']
      ring
    rw [hpv, dot_add_right, dot_smul_right, dot_smul_right,
      dot_comm (facetE2 p n h v₀) (facetE1 p n h v₀), h12, h2n]
    ring

lemma facetCoord2_inj {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    {v₀ : Fin 11} (hv₀ : dot n (p v₀) = h) {i j : Fin 11}
    (hi : dot n (p i) = h) (hj : dot n (p j) = h)
    (heq : facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p i) =
           facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p j)) :
    i = j := by
  by_contra hij
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn hh hh1 hv₀
  have h1 : dot (facetE1 p n h v₀) (p i) = dot (facetE1 p n h v₀) (p j) := congrArg Prod.fst heq
  have h2 : dot (facetE2 p n h v₀) (p i) = dot (facetE2 p n h v₀) (p j) := congrArg Prod.snd heq
  have hpi := onb_expand h11 h22 hn h12 h1n h2n (p i)
  have hpj := onb_expand h11 h22 hn h12 h1n h2n (p j)
  have h3 : dot n (p i) = dot n (p j) := hi.trans hj.symm
  rw [h1, h2, h3] at hpi
  exact hnc i j hij (hpi.trans hpj.symm)

/-- Stereographic parameter `t(i) = y_i / (r - x_i)` for `i ∈ S \ {v₀}`. -/
noncomputable def facetStereo (p : Configuration 11) (n : Dir) (h : ℝ) (v₀ i : Fin 11) : ℝ :=
  let e₁ := facetE1 p n h v₀
  let e₂ := facetE2 p n h v₀
  let r := Real.sqrt (1 - h ^ 2)
  let q := facetCoord2 e₁ e₂ (p i)
  q.2 / (r - q.1)

lemma facetStereo_inj {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    {v₀ : Fin 11} (hv₀ : dot n (p v₀) = h) {i j : Fin 11}
    (hi : dot n (p i) = h) (hj : dot n (p j) = h)
    (hi0 : i ≠ v₀) (hj0 : j ≠ v₀)
    (heq : facetStereo p n h v₀ i = facetStereo p n h v₀ j) :
    i = j := by
  have hr : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hci := facetCoord2_circle hs hn hh hh1 hv₀ hi
  have hcj := facetCoord2_circle hs hn hh hh1 hv₀ hj
  have hbase := facetCoord2_base hs hn hh hh1 hv₀
  have hnei : (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p i)).1 ≠ Real.sqrt (1 - h ^ 2) ∨
              (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p i)).2 ≠ 0 := by
    by_contra hc; push Not at hc
    apply hi0
    apply facetCoord2_inj hs hnc hn hh hh1 hv₀ hi hv₀
    rw [hbase]; exact Prod.ext hc.1 hc.2
  have hnej : (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p j)).1 ≠ Real.sqrt (1 - h ^ 2) ∨
              (facetCoord2 (facetE1 p n h v₀) (facetE2 p n h v₀) (p j)).2 ≠ 0 := by
    by_contra hc; push Not at hc
    apply hj0
    apply facetCoord2_inj hs hnc hn hh hh1 hv₀ hj hv₀
    rw [hbase]; exact Prod.ext hc.1 hc.2
  obtain ⟨_, hxi, hyi⟩ := circle_stereo_coords hr hci hnei
  obtain ⟨_, hxj, hyj⟩ := circle_stereo_coords hr hcj hnej
  apply facetCoord2_inj hs hnc hn hh hh1 hv₀ hi hj
  exact Prod.ext
    (by rw [hxi, hxj]; exact congrArg (fun t => Real.sqrt (1 - h ^ 2) * (t ^ 2 - 1) / (t ^ 2 + 1)) heq)
    (by rw [hyi, hyj]; exact congrArg (fun t => 2 * Real.sqrt (1 - h ^ 2) * t / (t ^ 2 + 1)) heq)

/-- Given a facet `S`, choose its unique outward normal, height, and base vertex `S.min'`. -/
noncomputable def facetNormal (p : Configuration 11) (S : Finset (Fin 11))
    (hF : IsFacet p S) : Dir :=
  Classical.choose hF.2

noncomputable def facetHeight (p : Configuration 11) (S : Finset (Fin 11))
    (hF : IsFacet p S) : ℝ :=
  Classical.choose (Classical.choose_spec hF.2)

def facetBase {p : Configuration 11} (S : Finset (Fin 11)) (hF : IsFacet p S) : Fin 11 :=
  S.min' (Finset.card_pos.mp (lt_of_lt_of_le (by decide) hF.1))

lemma facetBase_mem {p : Configuration 11} (S : Finset (Fin 11)) (hF : IsFacet p S) :
    facetBase S hF ∈ S :=
  Finset.min'_mem S _

lemma facetNormal_spec {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S) :
    dot (facetNormal p S hF) (facetNormal p S hF) = 1 ∧
    (∀ i : Fin 11, dot (facetNormal p S hF) (p i) ≤ facetHeight p S hF) ∧
    (∀ i : Fin 11, i ∈ S ↔ dot (facetNormal p S hF) (p i) = facetHeight p S hF) :=
  Classical.choose_spec (Classical.choose_spec hF.2)

/-- Deterministic cyclic vertex list of `S \ {v₀}` sorted in strictly descending order of
`facetStereo`, using `List.mergeSort`. -/
noncomputable def facetRest (p : Configuration 11) (S : Finset (Fin 11)) (hF : IsFacet p S) :
    List (Fin 11) :=
  letI := Classical.decRel (fun a b : Fin 11 =>
    facetStereo p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF) b ≤
    facetStereo p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF) a)
  (S.erase (facetBase S hF)).toList.mergeSort (fun a b =>
    decide (facetStereo p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF) b ≤
            facetStereo p (facetNormal p S hF) (facetHeight p S hF) (facetBase S hF) a))

noncomputable def facetCycle (p : Configuration 11) (S : Finset (Fin 11)) (hF : IsFacet p S) :
    List (Fin 11) :=
  facetBase S hF :: facetRest p S hF

/-- Fan triangles `(v₀, v_m, v_{m+1})` for consecutive pairs `(v_m, v_{m+1})` in `facetRest`. -/
def fanFromBase (v₀ : Fin 11) : List (Fin 11) → List Face
  | a :: b :: rest => (v₀, a, b) :: fanFromBase v₀ (b :: rest)
  | _ => []

noncomputable def facetFan (p : Configuration 11) (S : Finset (Fin 11)) (hF : IsFacet p S) :
    List Face :=
  fanFromBase (facetBase S hF) (facetRest p S hF)

/-! ### 5. Basic properties of `facetRest`, `facetCycle`, and `facetFan` -/

lemma facetRest_perm {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S) :
    (facetRest p S hF).Perm (S.erase (facetBase S hF)).toList := by
  classical
  exact List.mergeSort_perm _ _

lemma facetRest_nodup {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S) :
    (facetRest p S hF).Nodup :=
  (facetRest_perm hF).nodup_iff.mpr (Finset.nodup_toList _)

lemma mem_facetRest {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S) {x : Fin 11} :
    x ∈ facetRest p S hF ↔ x ∈ S ∧ x ≠ facetBase S hF := by
  rw [(facetRest_perm hF).mem_iff, Finset.mem_toList, Finset.mem_erase, and_comm]

lemma facetRest_length {p : Configuration 11} {S : Finset (Fin 11)} (hF : IsFacet p S) :
    (facetRest p S hF).length = S.card - 1 := by
  rw [(facetRest_perm hF).length_eq, Finset.length_toList,
    Finset.card_erase_of_mem (facetBase_mem S hF)]

lemma facetRest_pairwise_gt {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hF : IsFacet p S) :
    let v₀ := facetBase S hF
    let n := facetNormal p S hF
    let h := facetHeight p S hF
    (facetRest p S hF).Pairwise (fun a b => facetStereo p n h v₀ b < facetStereo p n h v₀ a) := by
  classical
  let v₀ := facetBase S hF
  let n := facetNormal p S hF
  let h := facetHeight p S hF
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
  have hle_pw : (facetRest p S hF).Pairwise
      (fun a b => facetStereo p n h v₀ b ≤ facetStereo p n h v₀ a) := by
    have hms := List.pairwise_mergeSort
      (le := fun a b : Fin 11 => decide (facetStereo p n h v₀ b ≤ facetStereo p n h v₀ a))
      (l := (S.erase v₀).toList)
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (facetStereo p n h v₀ b) (facetStereo p n h v₀ a))
    exact hms.imp (fun {a b} hab => by simpa [decide_eq_true_eq] using hab)
  have hnd : (facetRest p S hF).Nodup := facetRest_nodup hF
  have hmem : ∀ x ∈ facetRest p S hF, x ∈ S ∧ x ≠ v₀ :=
    fun x hx => (mem_facetRest hF).mp hx
  have hmem_pw : (facetRest p S hF).Pairwise
      (fun a b => (a ∈ S ∧ a ≠ v₀) ∧ (b ∈ S ∧ b ≠ v₀)) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj _ =>
      ⟨hmem _ (List.getElem_mem hi), hmem _ (List.getElem_mem hj)⟩
  have hcomb := (hle_pw.and hnd).and hmem_pw
  refine hcomb.imp ?_
  rintro a b ⟨⟨hba, hne⟩, ⟨haS, ha0⟩, ⟨hbS, hb0⟩⟩
  refine lt_of_le_of_ne hba fun heq => hne ?_
  exact facetStereo_inj hs hnc hn_u (hc.trans_le hge) hlt hnv₀
    ((hS a).mp haS) ((hS b).mp hbS) ha0 hb0 heq.symm

lemma mem_fanFromBase_iff {v₀ : Fin 11} {L : List (Fin 11)} {f : Face} :
    f ∈ fanFromBase v₀ L ↔
      ∃ (i : ℕ) (hi : i + 1 < L.length), f = (v₀, L[i], L[i + 1]) := by
  induction L with
  | nil => simp [fanFromBase]
  | cons a rest ih =>
    cases rest with
    | nil => simp [fanFromBase]
    | cons b rest' =>
      simp only [fanFromBase, List.mem_cons]
      constructor
      · rintro (rfl | hmem)
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := ih.mp hmem
          exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => left; rfl
        | succ j =>
          right
          exact ih.mpr ⟨j, by simpa using Nat.lt_of_succ_lt_succ hi, rfl⟩

lemma fanFromBase_length (v₀ : Fin 11) (L : List (Fin 11)) :
    (fanFromBase v₀ L).length = L.length - 1 := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [fanFromBase, List.length_cons] at ih ⊢
      omega

/-! ### 6. Polygon fan covering & interior disjointness in 2D -/

/-- Any point `z` in the 2D convex hull of `{q₀} ∪ {q_i | i < m}` on the circle of radius `r`,
where `q₀ = (r, 0)` and `q_i` have strictly decreasing stereographic parameters `t_0 > t_1 > ... > t_{m-1}`,
lies in some closed fan triangle `conv {q₀, q_i, q_{i+1}}`. -/
lemma circle_fan_covers {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 2 ≤ m)
    (q : Fin m → ℝ × ℝ)
    (hcirc : ∀ i : Fin m, (q i).1 ^ 2 + (q i).2 ^ 2 = r ^ 2)
    (hneq : ∀ i : Fin m, (q i).1 ≠ r ∨ (q i).2 ≠ 0)
    (hdec : ∀ i j : Fin m, i < j →
      (q j).2 / (r - (q j).1) < (q i).2 / (r - (q i).1))
    {z : ℝ × ℝ} {w₀ : ℝ} {w : Fin m → ℝ}
    (hw₀ : 0 ≤ w₀) (hw : ∀ i, 0 ≤ w i) (hsum : w₀ + ∑ i : Fin m, w i = 1)
    (hz1 : z.1 = w₀ * r + ∑ i : Fin m, w i * (q i).1)
    (hz2 : z.2 = ∑ i : Fin m, w i * (q i).2) :
    ∃ (i : ℕ) (hi : i + 1 < m) (a b c : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      z.1 = a * r + b * (q ⟨i, by omega⟩).1 + c * (q ⟨i + 1, hi⟩).1 ∧
      z.2 = b * (q ⟨i, by omega⟩).2 + c * (q ⟨i + 1, hi⟩).2 := by
  have hrx : ∀ i : Fin m, 0 < r - (q i).1 := fun i =>
    (circle_stereo_coords hr (hcirc i) (hneq i)).1
  let t : Fin m → ℝ := fun i => (q i).2 / (r - (q i).1)
  by_cases hbase : ∑ i : Fin m, w i = 0
  · have hw_zero : ∀ i : Fin m, w i = 0 := fun i =>
      le_antisymm (by
        have hle := Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)
        linarith) (hw i)
    have hw0_eq : w₀ = 1 := by linarith
    refine ⟨0, by omega, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp [hz1, hw0_eq, hw_zero]
    · simp [hz2, hw_zero]
  · have hrx_z : r - z.1 = ∑ i : Fin m, w i * (r - (q i).1) := by
      have h1 : r = w₀ * r + ∑ i : Fin m, w i * r := by
        rw [← Finset.sum_mul]; linear_combination -r * hsum
      rw [hz1]
      have h2 : ∑ i : Fin m, w i * (r - (q i).1) =
          (∑ i : Fin m, w i * r) - ∑ i : Fin m, w i * (q i).1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hrx_z_pos : 0 < r - z.1 := by
      have hex : ∃ i : Fin m, 0 < w i := by
        by_contra h; push Not at h
        apply hbase
        exact Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [hrx_z]
      have hterm : 0 < w i₀ * (r - (q i₀).1) := mul_pos hi₀ (hrx i₀)
      have hle := Finset.single_le_sum (f := fun i : Fin m => w i * (r - (q i).1))
        (fun i _ => mul_nonneg (hw i) (hrx i).le) (Finset.mem_univ i₀)
      linarith
    let tz := z.2 / (r - z.1)
    have htz_bounds : t ⟨m - 1, by omega⟩ ≤ tz ∧ tz ≤ t ⟨0, by omega⟩ := by
      have hnum : z.2 = ∑ i : Fin m, (w i * (r - (q i).1)) * t i := by
        rw [hz2]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [t]; field_simp [(hrx i).ne']
      constructor
      · rw [le_div_iff₀ hrx_z_pos, hnum, hrx_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hti : t ⟨m - 1, by omega⟩ ≤ t i := by
          by_cases heq : i.val = m - 1
          · have : i = ⟨m - 1, by omega⟩ := Fin.ext heq; rw [this]
          · exact (hdec i ⟨m - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))).le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hti (mul_nonneg (hw i) (hrx i).le)
      · rw [div_le_iff₀ hrx_z_pos, hnum, hrx_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hti : t i ≤ t ⟨0, by omega⟩ := by
          by_cases heq : i.val = 0
          · have : i = ⟨0, by omega⟩ := Fin.ext heq; rw [this]
          · exact (hdec ⟨0, by omega⟩ i (Fin.lt_def.mpr (by dsimp; omega))).le
        rw [mul_comm (t ⟨0, by omega⟩)]
        exact mul_le_mul_of_nonneg_left hti (mul_nonneg (hw i) (hrx i).le)
    have hex_idx : ∃ (i : ℕ) (hi : i + 1 < m),
        t ⟨i + 1, hi⟩ ≤ tz ∧ tz ≤ t ⟨i, by omega⟩ := by
      have hfind : ∀ (k : ℕ) (hk : k < m), t ⟨k, hk⟩ ≤ tz →
          ∃ (i : ℕ) (hi : i + 1 < m), t ⟨i + 1, hi⟩ ≤ tz ∧ tz ≤ t ⟨i, by omega⟩ := by
        intro k
        induction k with
        | zero =>
          intro _ h0
          exact ⟨0, by omega,
            (hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))).le.trans h0,
            htz_bounds.2⟩
        | succ k' ih =>
          intro hk hsucc
          by_cases hle' : tz ≤ t ⟨k', by omega⟩
          · exact ⟨k', hk, hsucc, hle'⟩
          · exact ih (by omega) (le_of_not_ge hle')
      exact hfind (m - 1) (by omega) htz_bounds.1
    obtain ⟨i, hi, hlow, hhigh⟩ := hex_idx
    let q0 : ℝ × ℝ := (r, 0)
    let qa := q ⟨i, by omega⟩
    let qb := q ⟨i + 1, hi⟩
    let D := det2 q0 qa qb
    have hD_pos : 0 < D := by
      dsimp [D, q0, qa, qb]
      rw [det2_from_base (hrx ⟨i, by omega⟩) (hrx ⟨i + 1, hi⟩)]
      have hlt := hdec ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega))
      exact mul_pos (mul_pos (hrx _) (hrx _)) (sub_pos.mpr hlt)
    let b := det2 q0 z qb / D
    let c := det2 q0 qa z / D
    let a := det2 qa qb z / D
    have hD_ne : (qa.1 - q0.1) * (qb.2 - q0.2) - (qa.2 - q0.2) * (qb.1 - q0.1) ≠ 0 := hD_pos.ne'
    have hsum_abc : a + b + c = 1 := by
      dsimp [a, b, c, D]
      simp only [det2]
      field_simp [hD_ne]
      ring
    have hz_x : z.1 = a * q0.1 + b * qa.1 + c * qb.1 := by
      dsimp [a, b, c, D]
      simp only [det2]
      field_simp [hD_ne]
      ring
    have hz_y : z.2 = a * q0.2 + b * qa.2 + c * qb.2 := by
      dsimp [a, b, c, D]
      simp only [det2]
      field_simp [hD_ne]
      ring
    have hb_nn : 0 ≤ b := by
      apply div_nonneg _ hD_pos.le
      dsimp [q0, qb]
      rw [det2_from_base hrx_z_pos (hrx ⟨i + 1, hi⟩)]
      exact mul_nonneg (mul_nonneg hrx_z_pos.le (hrx _).le) (sub_nonneg.mpr hlow)
    have hc_nn : 0 ≤ c := by
      apply div_nonneg _ hD_pos.le
      dsimp [q0, qa]
      rw [det2_from_base (hrx ⟨i, by omega⟩) hrx_z_pos]
      exact mul_nonneg (mul_nonneg (hrx _).le hrx_z_pos.le) (sub_nonneg.mpr hhigh)
    have ha_nn : 0 ≤ a := by
      apply div_nonneg _ hD_pos.le
      have haff : det2 qa qb z =
          w₀ * det2 qa qb q0 + ∑ j : Fin m, w j * det2 qa qb (q j) := by
        simp only [det2, hz1, hz2, q0]
        have h1 : ∑ j : Fin m, w j * ((qb.1 - qa.1) * (q j).2 - (qb.2 - qa.2) * (q j).1) =
            (qb.1 - qa.1) * (∑ j : Fin m, w j * (q j).2) -
            (qb.2 - qa.2) * (∑ j : Fin m, w j * (q j).1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h3 : ∑ j : Fin m, w j * ((qb.1 - qa.1) * ((q j).2 - qa.2) - (qb.2 - qa.2) * ((q j).1 - qa.1)) =
            (∑ j : Fin m, w j * ((qb.1 - qa.1) * (q j).2 - (qb.2 - qa.2) * (q j).1)) +
            (∑ j : Fin m, w j) * (qa.1 * (qb.2 - qa.2) - qa.2 * (qb.1 - qa.1)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h3, h1]
        have hw0_sub : w₀ = 1 - ∑ j : Fin m, w j := by linarith
        rw [hw0_sub]
        ring
      rw [haff]
      apply add_nonneg
      · apply mul_nonneg hw₀
        rw [det2_cycle]
        exact hD_pos.le
      · apply Finset.sum_nonneg
        intro j _
        apply mul_nonneg (hw j)
        by_cases hj1 : j = ⟨i, by omega⟩
        · subst hj1; simp [det2, qa]
        · by_cases hj2 : j = ⟨i + 1, hi⟩
          · subst hj2; simp only [det2, qb]; linarith
          · have hqi := circle_stereo_coords hr (hcirc ⟨i, by omega⟩) (hneq ⟨i, by omega⟩)
            have hqi1 := circle_stereo_coords hr (hcirc ⟨i + 1, hi⟩) (hneq ⟨i + 1, hi⟩)
            have hqj := circle_stereo_coords hr (hcirc j) (hneq j)
            have hdet_eq : det2 qa qb (q j) =
                4 * r ^ 2 * (t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩) *
                  (t ⟨i + 1, hi⟩ - t j) * (t ⟨i, by omega⟩ - t j) /
                  ((t ⟨i, by omega⟩ ^ 2 + 1) * (t ⟨i + 1, hi⟩ ^ 2 + 1) * (t j ^ 2 + 1)) := by
              have eqa : qa = (r * (t ⟨i, by omega⟩ ^ 2 - 1) / (t ⟨i, by omega⟩ ^ 2 + 1),
                               2 * r * t ⟨i, by omega⟩ / (t ⟨i, by omega⟩ ^ 2 + 1)) :=
                Prod.ext hqi.2.1 hqi.2.2
              have eqb : qb = (r * (t ⟨i + 1, hi⟩ ^ 2 - 1) / (t ⟨i + 1, hi⟩ ^ 2 + 1),
                               2 * r * t ⟨i + 1, hi⟩ / (t ⟨i + 1, hi⟩ ^ 2 + 1)) :=
                Prod.ext hqi1.2.1 hqi1.2.2
              have eqj : q j = (r * (t j ^ 2 - 1) / (t j ^ 2 + 1),
                                2 * r * t j / (t j ^ 2 + 1)) :=
                Prod.ext hqj.2.1 hqj.2.2
              rw [eqa, eqb, eqj]
              exact det2_three_stereo
            rw [hdet_eq]
            apply div_nonneg _ (by positivity)
            have h12 : 0 < t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩ :=
              sub_pos.mpr (hdec ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega)))
            have hj_ord : j.val < i ∨ i + 1 < j.val := by
              have hne1 : j.val ≠ i := fun h => hj1 (Fin.ext h)
              have hne2 : j.val ≠ i + 1 := fun h => hj2 (Fin.ext h)
              omega
            have hcoeff : 0 ≤ 4 * r ^ 2 * (t ⟨i, by omega⟩ - t ⟨i + 1, hi⟩) := by
              positivity
            rcases hj_ord with hlt | hgt
            · have hja : t ⟨i, by omega⟩ - t j < 0 :=
                sub_neg.mpr (hdec j ⟨i, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
              have hjb : t ⟨i + 1, hi⟩ - t j < 0 :=
                sub_neg.mpr (hdec j ⟨i + 1, hi⟩ (Fin.lt_def.mpr (by dsimp; omega)))
              have hprod : 0 ≤ (t ⟨i + 1, hi⟩ - t j) * (t ⟨i, by omega⟩ - t j) :=
                mul_nonneg_of_nonpos_of_nonpos hjb.le hja.le
              rw [mul_assoc]
              exact mul_nonneg hcoeff hprod
            · have hja : 0 < t ⟨i, by omega⟩ - t j :=
                sub_pos.mpr (hdec ⟨i, by omega⟩ j (Fin.lt_def.mpr (by dsimp; omega)))
              have hjb : 0 < t ⟨i + 1, hi⟩ - t j :=
                sub_pos.mpr (hdec ⟨i + 1, hi⟩ j (Fin.lt_def.mpr (by dsimp; omega)))
              have hprod : 0 ≤ (t ⟨i + 1, hi⟩ - t j) * (t ⟨i, by omega⟩ - t j) :=
                mul_nonneg hjb.le hja.le
              rw [mul_assoc]
              exact mul_nonneg hcoeff hprod
    exact ⟨i, hi, a, b, c, ha_nn, hb_nn, hc_nn, hsum_abc, hz_x, by simpa [q0] using hz_y⟩

/-- Two distinct open fan triangles on the circle are disjoint. -/
lemma circle_fan_disjoint {r : ℝ} (hr : 0 < r) {m : ℕ}
    (q : Fin m → ℝ × ℝ)
    (hcirc : ∀ i : Fin m, (q i).1 ^ 2 + (q i).2 ^ 2 = r ^ 2)
    (hneq : ∀ i : Fin m, (q i).1 ≠ r ∨ (q i).2 ≠ 0)
    (hdec : ∀ i j : Fin m, i < j →
      (q j).2 / (r - (q j).1) < (q i).2 / (r - (q i).1))
    {i₁ i₂ : ℕ} (hi₁ : i₁ + 1 < m) (hi₂ : i₂ + 1 < m) (hne : i₁ ≠ i₂)
    {z : ℝ × ℝ}
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hc₁ : 0 < c₁) (hs₁ : a₁ + b₁ + c₁ = 1)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂) (hs₂ : a₂ + b₂ + c₂ = 1)
    (hx₁ : z.1 = a₁ * r + b₁ * (q ⟨i₁, by omega⟩).1 + c₁ * (q ⟨i₁ + 1, hi₁⟩).1)
    (hy₁ : z.2 = b₁ * (q ⟨i₁, by omega⟩).2 + c₁ * (q ⟨i₁ + 1, hi₁⟩).2)
    (hx₂ : z.1 = a₂ * r + b₂ * (q ⟨i₂, by omega⟩).1 + c₂ * (q ⟨i₂ + 1, hi₂⟩).1)
    (hy₂ : z.2 = b₂ * (q ⟨i₂, by omega⟩).2 + c₂ * (q ⟨i₂ + 1, hi₂⟩).2) :
    False := by
  suffices h : ∀ (j₁ j₂ : ℕ) (hj₁ : j₁ + 1 < m) (hj₂ : j₂ + 1 < m), j₁ < j₂ →
      ∀ (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
        0 < x₁ → 0 < y₁ → 0 < z₁ → x₁ + y₁ + z₁ = 1 →
        0 < x₂ → 0 < y₂ → 0 < z₂ → x₂ + y₂ + z₂ = 1 →
        z.1 = x₁ * r + y₁ * (q ⟨j₁, by omega⟩).1 + z₁ * (q ⟨j₁ + 1, hj₁⟩).1 →
        z.2 = y₁ * (q ⟨j₁, by omega⟩).2 + z₁ * (q ⟨j₁ + 1, hj₁⟩).2 →
        z.1 = x₂ * r + y₂ * (q ⟨j₂, by omega⟩).1 + z₂ * (q ⟨j₂ + 1, hj₂⟩).1 →
        z.2 = y₂ * (q ⟨j₂, by omega⟩).2 + z₂ * (q ⟨j₂ + 1, hj₂⟩).2 → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h i₁ i₂ hi₁ hi₂ hlt a₁ b₁ c₁ a₂ b₂ c₂ ha₁ hb₁ hc₁ hs₁ ha₂ hb₂ hc₂ hs₂ hx₁ hy₁ hx₂ hy₂
    · exact h i₂ i₁ hi₂ hi₁ hgt a₂ b₂ c₂ a₁ b₁ c₁ ha₂ hb₂ hc₂ hs₂ ha₁ hb₁ hc₁ hs₁ hx₂ hy₂ hx₁ hy₁
  intro j₁ j₂ hj₁ hj₂ hlt x₁ y₁ z₁ x₂ y₂ z₂ _ hy1 _ hs1 _ hy2 hz2 hs2 hzx1 hzy1 hzx2 hzy2
  have hrx : ∀ i : Fin m, 0 < r - (q i).1 := fun i =>
    (circle_stereo_coords hr (hcirc i) (hneq i)).1
  let q0 : ℝ × ℝ := (r, 0)
  let qm := q ⟨j₁ + 1, hj₁⟩
  have haff : ∀ (x y z' : ℝ) (qa qb : ℝ × ℝ), x + y + z' = 1 →
      z.1 = x * r + y * qa.1 + z' * qb.1 → z.2 = y * qa.2 + z' * qb.2 →
      det2 q0 qm z = y * det2 q0 qm qa + z' * det2 q0 qm qb := by
    intro x y z' qa qb hsum hx hy
    simp only [det2, q0, hx, hy]
    have hx' : x = 1 - y - z' := by linarith
    rw [hx']; ring
  have hL1 : det2 q0 qm z < 0 := by
    rw [haff x₁ y₁ z₁ (q ⟨j₁, by omega⟩) qm hs1 hzx1 hzy1]
    have hself : det2 q0 qm qm = 0 := by simp only [det2]; ring
    rw [hself, mul_zero, add_zero]
    have hneg : det2 q0 qm (q ⟨j₁, by omega⟩) < 0 := by
      dsimp [q0, qm]
      rw [det2_from_base (hrx ⟨j₁ + 1, hj₁⟩) (hrx ⟨j₁, by omega⟩)]
      have hlt_t := hdec ⟨j₁, by omega⟩ ⟨j₁ + 1, hj₁⟩ (Fin.lt_def.mpr (by dsimp; omega))
      exact mul_neg_of_pos_of_neg (mul_pos (hrx _) (hrx _)) (sub_neg.mpr hlt_t)
    exact mul_neg_of_pos_of_neg hy1 hneg
  have hL2 : 0 < det2 q0 qm z := by
    rw [haff x₂ y₂ z₂ (q ⟨j₂, by omega⟩) (q ⟨j₂ + 1, hj₂⟩) hs2 hzx2 hzy2]
    have h1 : 0 ≤ det2 q0 qm (q ⟨j₂, by omega⟩) := by
      dsimp [q0, qm]
      rw [det2_from_base (hrx ⟨j₁ + 1, hj₁⟩) (hrx ⟨j₂, by omega⟩)]
      by_cases heq : j₁ + 1 = j₂
      · have : (⟨j₁ + 1, hj₁⟩ : Fin m) = ⟨j₂, by omega⟩ := Fin.ext heq
        rw [this, sub_self, mul_zero]
      · have hlt_t := hdec ⟨j₁ + 1, hj₁⟩ ⟨j₂, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        exact (mul_pos (mul_pos (hrx _) (hrx _)) (sub_pos.mpr hlt_t)).le
    have h2 : 0 < det2 q0 qm (q ⟨j₂ + 1, hj₂⟩) := by
      dsimp [q0, qm]
      rw [det2_from_base (hrx ⟨j₁ + 1, hj₁⟩) (hrx ⟨j₂ + 1, hj₂⟩)]
      have hlt_t := hdec ⟨j₁ + 1, hj₁⟩ ⟨j₂ + 1, hj₂⟩ (Fin.lt_def.mpr (by dsimp; omega))
      exact mul_pos (mul_pos (hrx _) (hrx _)) (sub_pos.mpr hlt_t)
    nlinarith
  linarith

/-! ### 7. All facets and the global face list `hullFaces p` -/

/-- The finite set of all exposed 2D facets of `hull p`. -/
noncomputable def allFacets (p : Configuration 11) : Finset (Finset (Fin 11)) :=
  letI := Classical.decPred (IsFacet p)
  Finset.univ.filter (IsFacet p)

/-- The list of all fan triangles across all facets of `hull p`. -/
noncomputable def hullFaces (p : Configuration 11) : List Face :=
  letI := Classical.decPred (IsFacet p)
  (allFacets p).toList.attach.flatMap fun ⟨S, hS⟩ =>
    facetFan p S (Finset.mem_filter.mp ((Finset.mem_toList).mp hS)).2

lemma mem_hullFaces_iff (p : Configuration 11) (f : Face) :
    f ∈ hullFaces p ↔ ∃ (S : Finset (Fin 11)) (hF : IsFacet p S), f ∈ facetFan p S hF := by
  classical
  simp only [hullFaces, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨S, hS, hf⟩
    exact ⟨S, (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2, hf⟩
  · rintro ⟨S, hF, hf⟩
    exact ⟨S, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hF⟩), hf⟩

/-- Every face in `facetFan p S hF` has 3 distinct vertices, all in `S`. -/
lemma facetFan_face_card_three {p : Configuration 11}
    {S : Finset (Fin 11)} (hF : IsFacet p S) {f : Face} (hf : f ∈ facetFan p S hF) :
    (faceToFinset f).card = 3 ∧ faceToFinset f ⊆ S := by
  obtain ⟨i, hi, rfl⟩ := mem_fanFromBase_iff.mp hf
  let v₀ := facetBase S hF
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hmem1 := (mem_facetRest hF).mp (List.getElem_mem (by omega : i < (facetRest p S hF).length))
  have hmem2 := (mem_facetRest hF).mp (List.getElem_mem hi)
  have hnd := facetRest_nodup hF
  have hne12 : (facetRest p S hF)[i] ≠ (facetRest p S hF)[i + 1] := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hidx : (⟨i, by omega⟩ : Fin (facetRest p S hF).length) = ⟨i + 1, hi⟩ := hinj heq
    simp at hidx
  constructor
  · simp only [faceToFinset]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hmem1.2.symm, hmem2.2.symm⟩
  · intro x hx
    simp only [faceToFinset, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv₀S
    · exact hmem1.1
    · exact hmem2.1

/-- If a face `f` has `faceToFinset f ⊆ S₁` and `faceToFinset f ⊆ S₂` for two facets `S₁, S₂`,
and `(faceToFinset f).card = 3`, then `S₁ = S₂`. -/
lemma facet_eq_of_face_subset {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S₁ S₂ : Finset (Fin 11)} (hF₁ : IsFacet p S₁) (hF₂ : IsFacet p S₂)
    {f : Face} (hcard : (faceToFinset f).card = 3)
    (hsub₁ : faceToFinset f ⊆ S₁) (hsub₂ : faceToFinset f ⊆ S₂) :
    S₁ = S₂ := by
  have hne12 : f.1 ≠ f.2.1 := by
    intro h; simp [faceToFinset, h] at hcard; have := Finset.card_le_two (a := f.2.1) (b := f.2.2); omega
  have hne13 : f.1 ≠ f.2.2 := by
    intro h; simp [faceToFinset, h] at hcard; have := Finset.card_le_two (a := f.2.1) (b := f.2.2); omega
  have hne23 : f.2.1 ≠ f.2.2 := by
    intro h; simp [faceToFinset, h] at hcard; have := Finset.card_le_two (a := f.1) (b := f.2.2); omega
  obtain ⟨hn₁, hle₁, hS₁⟩ := facetNormal_spec hF₁
  obtain ⟨hn₂, hle₂, hS₂⟩ := facetNormal_spec hF₂
  have hh₁ := (facet_height_bounds hs hnc hc hball hF₁.1 hn₁ hle₁ hS₁).1
  have hh₂ := (facet_height_bounds hs hnc hc hball hF₂.1 hn₂ hle₂ hS₂).1
  have h1S₁ : f.1 ∈ S₁ := hsub₁ (by simp [faceToFinset])
  have h2S₁ : f.2.1 ∈ S₁ := hsub₁ (by simp [faceToFinset])
  have h3S₁ : f.2.2 ∈ S₁ := hsub₁ (by simp [faceToFinset])
  have h1S₂ : f.1 ∈ S₂ := hsub₂ (by simp [faceToFinset])
  have h2S₂ : f.2.1 ∈ S₂ := hsub₂ (by simp [faceToFinset])
  have h3S₂ : f.2.2 ∈ S₂ := hsub₂ (by simp [faceToFinset])
  obtain ⟨heqn, heqh⟩ := normal_unique_of_three hs hnc hne12 hne13 hne23 hn₁ hn₂
    (hc.trans_le hh₁) (hc.trans_le hh₂)
    ((hS₁ _).mp h1S₁) ((hS₁ _).mp h2S₁) ((hS₁ _).mp h3S₁)
    ((hS₂ _).mp h1S₂) ((hS₂ _).mp h2S₂) ((hS₂ _).mp h3S₂)
  ext x
  rw [hS₁, hS₂, heqn, heqh]

/-- Within a single facet, `facetFan p S hF` has no duplicate `faceToFinset`. -/
lemma facetFan_nodup_finset {p : Configuration 11}
    {S : Finset (Fin 11)} (hF : IsFacet p S) :
    ((facetFan p S hF).map faceToFinset).Nodup := by
  let L := facetRest p S hF
  let v₀ := facetBase S hF
  have hnd : L.Nodup := facetRest_nodup hF
  have hmem : ∀ x ∈ L, x ≠ v₀ := fun x hx => ((mem_facetRest hF).mp hx).2
  have haux : ∀ (M : List (Fin 11)), M.Nodup → (∀ x ∈ M, x ≠ v₀) →
      ((fanFromBase v₀ M).map faceToFinset).Nodup := by
    intro M
    induction M with
    | nil => intros; simp [fanFromBase]
    | cons a rest ih =>
      intro hndM hmemM
      cases rest with
      | nil => simp [fanFromBase]
      | cons b rest' =>
        simp only [fanFromBase, List.map_cons, List.nodup_cons]
        constructor
        · intro hmem_in
          rw [List.mem_map] at hmem_in
          obtain ⟨g, hg, heq⟩ := hmem_in
          obtain ⟨i, hi, rfl⟩ := mem_fanFromBase_iff.mp hg
          have ha_in : a ∈ faceToFinset (v₀, (b :: rest')[i], (b :: rest')[i + 1]) := by
            rw [heq]; simp [faceToFinset]
          simp only [faceToFinset, mem_insert, mem_singleton] at ha_in
          have ha_not : a ∉ b :: rest' := (List.nodup_cons.mp hndM).1
          rcases ha_in with ha_eq | h1 | h2
          · exact hmemM a List.mem_cons_self ha_eq
          · exact ha_not (h1 ▸ List.getElem_mem (by omega))
          · exact ha_not (h2 ▸ List.getElem_mem hi)
        · exact ih (List.nodup_cons.mp hndM).2 (fun x hx => hmemM x (List.mem_cons_of_mem a hx))
  exact haux L hnd hmem

/-- `((hullFaces p).map faceToFinset).Nodup`. -/
theorem hullFaces_nodup {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    ((hullFaces p).map faceToFinset).Nodup := by
  classical
  simp only [hullFaces, List.map_flatMap]
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS⟩ _
    exact facetFan_nodup_finset (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2
  · have hnd_list : (allFacets p).toList.Nodup := Finset.nodup_toList _
    have hnd_att : (allFacets p).toList.attach.Nodup := List.nodup_attach.mpr hnd_list
    refine hnd_att.imp ?_
    intro x₁ x₂ hne t ht₁ ht₂
    rw [List.mem_map] at ht₁ ht₂
    obtain ⟨f₁, hf₁, rfl⟩ := ht₁
    obtain ⟨f₂, hf₂, heq⟩ := ht₂
    have hF₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp x₁.2)).2
    have hF₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp x₂.2)).2
    obtain ⟨hcard₁, hsub₁⟩ := facetFan_face_card_three hF₁ hf₁
    obtain ⟨_, hsub₂⟩ := facetFan_face_card_three hF₂ hf₂
    rw [heq] at hsub₂
    have hSeq := facet_eq_of_face_subset hs hnc hc hball hF₁ hF₂ hcard₁ hsub₁ hsub₂
    exact hne (Subtype.ext hSeq)

/-- Condition 1: every face in `listToTriangulation (hullFaces p)` has cardinality 3. -/
theorem hullFaces_all_triangles {p : Configuration 11} :
    ∀ f ∈ listToTriangulation (hullFaces p), f.card = 3 := by
  intro t ht
  simp only [listToTriangulation, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨f, hf, rfl⟩ := ht
  obtain ⟨S, hF, hfS⟩ := (mem_hullFaces_iff p f).mp hf
  exact (facetFan_face_card_three hF hfS).1

/-! ### 8. `BoundaryMesh p (hullFaces p)` -/

/-- Every supporting contact set of size 1 or 2 is contained in a 2D facet `S` (`IsFacet p S`). -/
lemma exists_facet_superset_of_support {p : Configuration 11}
    (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {n : Dir} (hn : dot n n = 1) {h : ℝ} (hle : ∀ i, dot n (p i) ≤ h)
    {A : Finset (Fin 11)} (hA : ∀ i, i ∈ A ↔ dot n (p i) = h) (hAne : A.Nonempty) :
    ∃ S : Finset (Fin 11), IsFacet p S ∧ A ⊆ S := by
  have hnotuniv : ∀ (n0 : Dir) (h0 : ℝ) (B : Finset (Fin 11)),
      dot n0 n0 = 1 → (∀ i, dot n0 (p i) ≤ h0) → (∀ i, i ∈ B ↔ dot n0 (p i) = h0) →
      (Finset.univ \ B).Nonempty := by
    intro n0 h0 B hn0 hle0 hB0
    have hh0 : c ≤ h0 := support_height_pos_of_ball hc hball hn0 hle0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hall : ∀ i : Fin 11, dot n0 (p i) = h0 := fun i => (hB0 i).mp (hemp (Finset.mem_univ i))
    have h0mem : (0 : E3) ∈ hull p := hball (Metric.mem_closedBall_self hc.le)
    let f : E3 →ₗ[ℝ] ℝ := (innerSL ℝ (toLp 2 n0 : E3)).toLinearMap
    have hsub : hull p ⊆ {x : E3 | f x = h0} := by
      have hconv : Convex ℝ {x : E3 | f x = h0} := by
        intro x hx y hy a b _ _ hab
        change f (a • x + b • y) = h0
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy]
        linear_combination h0 * hab
      apply convexHull_min _ hconv
      rintro _ ⟨i, rfl⟩
      change ⟪(toLp 2 n0 : E3), (toLp 2 (p i) : E3)⟫ = h0
      rw [inner_toLp_eq_dot]
      exact hall i
    have hf0 : f 0 = h0 := hsub h0mem
    rw [map_zero] at hf0
    linarith
  have hstep2 : ∀ (n0 : Dir) (h0 : ℝ) (B : Finset (Fin 11)),
      dot n0 n0 = 1 → (∀ i, dot n0 (p i) ≤ h0) → (∀ i, i ∈ B ↔ dot n0 (p i) = h0) →
      2 ≤ B.card → ∃ S, IsFacet p S ∧ B ⊆ S := by
    intro n0 h0 B hn0 hle0 hB0 hcard
    by_cases h3 : 3 ≤ B.card
    · exact ⟨B, ⟨h3, n0, h0, hn0, hle0, hB0⟩, Subset.rfl⟩
    · have h2 : B.card = 2 := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      have hBeq : B = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab, h2]
      let d := sub3 (p b) (p a)
      have hd_ne : d ≠ 0 := by
        intro hz; apply hnc a b hab; funext k
        have hk := congrFun hz k; simp only [d, sub3, Pi.zero_apply] at hk; linarith
      have hnd : dot n0 d = 0 := by
        simp only [d, dot_sub_right, (hB0 b).mp hb, (hB0 a).mp ha, sub_self]
      let w := cross3 n0 d
      have hww : dot w w = dot d d := by
        simp only [w, dot_cross_self, hn0, hnd]; ring
      have hw_pos : 0 < dot w w := by rw [hww]; exact (dot_self_pos_iff d).mpr hd_ne
      let u := smul3 (Real.sqrt (dot w w))⁻¹ w
      have huu : dot u u = 1 := by
        simp only [u, dot_smul_left, dot_smul_right]
        have hsq : Real.sqrt (dot w w) ^ 2 = dot w w := Real.sq_sqrt hw_pos.le
        have hpos := Real.sqrt_pos.mpr hw_pos
        field_simp [hpos.ne']; linarith
      have hnu : dot n0 u = 0 := by
        simp only [u, w, dot_smul_right, dot_cross_left, mul_zero]
      have hud : dot u d = 0 := by
        simp only [u, w, dot_smul_left, dot_comm (cross3 n0 d) d, dot_cross_right, mul_zero]
      have hub : dot u (p b) = dot u (p a) := by
        have : dot u (p b) - dot u (p a) = 0 := by simpa only [d, dot_sub_right] using hud
        linarith
      have huB : ∀ i ∈ B, dot u (p i) ≤ dot u (p a) := by
        intro i hi; rw [hBeq] at hi; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact le_rfl
        · exact hub.le
      obtain ⟨_, n', _, hn', hle', hkeep, _, jstar, hjstar, hjstar_eq⟩ :=
        tilt_supporting_plane hn0 huu hnu hle0 hB0 ha huB (hnotuniv n0 h0 B hn0 hle0 hB0)
      let S := Finset.univ.filter (fun i => dot n' (p i) = dot n' (p a))
      have hBsub : B ⊆ S := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ i, hkeep i hi ?_⟩
        rw [hBeq] at hi; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · rfl
        · exact hub
      have hjstarS : jstar ∈ S := mem_filter.mpr ⟨mem_univ jstar, hjstar_eq⟩
      have hjstarNotB : jstar ∉ B := (mem_sdiff.mp hjstar).2
      have hScard : 3 ≤ S.card := by
        have hsub' : insert jstar B ⊆ S := insert_subset hjstarS hBsub
        have hle_c := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hjstarNotB, h2] at hle_c
        exact hle_c
      exact ⟨S, ⟨hScard, n', dot n' (p a), hn', hle', fun i => by simp [S]⟩, hBsub⟩
  by_cases h2 : 2 ≤ A.card
  · exact hstep2 n h A hn hle hA h2
  · have h1 : A.card = 1 := by
      have := Finset.card_pos.mpr hAne; omega
    obtain ⟨a, ha⟩ := hAne
    have hAeq : A = {a} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha)
      simp [h1]
    obtain ⟨u, huu, hnu⟩ := exists_unit_orth n hn
    have huA : ∀ i ∈ A, dot u (p i) ≤ dot u (p a) := by
      intro i hi; rw [hAeq, mem_singleton] at hi; rw [hi]
    obtain ⟨_, n', _, hn', hle', hkeep, _, jstar, hjstar, hjstar_eq⟩ :=
      tilt_supporting_plane hn huu hnu hle hA ha huA (hnotuniv n h A hn hle hA)
    let B := Finset.univ.filter (fun i => dot n' (p i) = dot n' (p a))
    have hAsub : A ⊆ B := by
      intro i hi; rw [hAeq, mem_singleton] at hi; rw [hi]
      exact mem_filter.mpr ⟨mem_univ a, rfl⟩
    have hBcard : 2 ≤ B.card := by
      have hjstarB : jstar ∈ B := mem_filter.mpr ⟨mem_univ jstar, hjstar_eq⟩
      have hjstarNotA : jstar ∉ A := (mem_sdiff.mp hjstar).2
      have hsub' : insert jstar A ⊆ B := insert_subset hjstarB hAsub
      have hle_c := Finset.card_le_card hsub'
      rw [Finset.card_insert_of_notMem hjstarNotA, h1] at hle_c
      exact hle_c
    obtain ⟨S, hFS, hBS⟩ := hstep2 n' (dot n' (p a)) B hn' hle' (fun i => by simp [B]) hBcard
    exact ⟨S, hFS, hAsub.trans hBS⟩

/-- Any point `x ∈ convexHull ℝ ((fun i => toLp 2 (p i)) '' S)` of a facet `S` is covered by
some closed fan triangle `f ∈ facetFan p S hF`. -/
lemma facet_fan_covers {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p)
    {S : Finset (Fin 11)} (hF : IsFacet p S)
    {x : E3} (hx : x ∈ convexHull ℝ ((fun i : Fin 11 => (toLp 2 (p i) : E3)) '' (S : Set (Fin 11)))) :
    ∃ f ∈ facetFan p S hF, flat p f (ofLp x) false := by
  classical
  let v₀ := facetBase S hF
  let n := facetNormal p S hF
  let h := facetHeight p S hF
  obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
  obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
  have hh_pos : 0 < h := hc.trans_le hge
  have hr_pos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hv₀S : v₀ ∈ S := facetBase_mem S hF
  have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
  obtain ⟨h11, h22, h12, h1n, h2n⟩ := facetFrame_orthonormal hs hn_u hh_pos hlt hnv₀
  let e₁ := facetE1 p n h v₀
  let e₂ := facetE2 p n h v₀
  rw [_root_.convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hx_eq⟩ := hx
  have hidx : ∀ a ∈ t, ∃ i ∈ S, (toLp 2 (p i) : E3) = z a := by
    intro a ha
    obtain ⟨i, hiS, hiz⟩ := hz_mem a ha
    exact ⟨i, hiS, hiz⟩
  let pick : ι → Fin 11 := fun a => if ha : a ∈ t then Classical.choose (hidx a ha) else v₀
  have hpick_S : ∀ a ∈ t, pick a ∈ S := fun a ha => by
    simp only [pick, dif_pos ha]; exact (Classical.choose_spec (hidx a ha)).1
  have hpick_eq : ∀ a ∈ t, (toLp 2 (p (pick a)) : E3) = z a := fun a ha => by
    simp only [pick, dif_pos ha]; exact (Classical.choose_spec (hidx a ha)).2
  let W : Fin 11 → ℝ := fun i => ∑ a ∈ t.filter (fun a => pick a = i), w a
  have hW_nn : ∀ i : Fin 11, 0 ≤ W i := fun i =>
    Finset.sum_nonneg fun a ha => hw_nn a (Finset.mem_filter.mp ha).1
  have hW_sum : ∑ i ∈ S, W i = 1 := by
    rw [← hw_sum]
    simpa [W] using (Finset.sum_fiberwise_of_maps_to hpick_S w)
  have hx_dir : ∀ k : Fin 3, ofLp x k = ∑ i ∈ S, W i * p i k := by
    intro k
    rw [← hx_eq]
    have hsum_vec : t.centerMass w z = ∑ a ∈ t, w a • z a := by
      simp [Finset.centerMass, hw_sum]
    rw [hsum_vec]
    have h1 : ofLp (∑ a ∈ t, w a • z a) k = ∑ a ∈ t, w a * p (pick a) k := by
      let coord : E3 →ₗ[ℝ] ℝ :=
        { toFun := fun v => ofLp v k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change coord (∑ a ∈ t, w a • z a) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_smul, ← hpick_eq a ha]
      rfl
    rw [h1]
    have h2 := Finset.sum_fiberwise_of_maps_to (g := pick) (s := t) (t := S) hpick_S
      (fun a => w a * p (pick a) k)
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [W, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  let L := facetRest p S hF
  have hL_len : L.length = S.card - 1 := facetRest_length hF
  have hm : 2 ≤ L.length := by have := hF.1; omega
  let q : Fin L.length → ℝ × ℝ := fun idx => facetCoord2 e₁ e₂ (p (L[idx.val]))
  have hq_S : ∀ idx : Fin L.length, L[idx.val] ∈ S ∧ L[idx.val] ≠ v₀ := fun idx =>
    (mem_facetRest hF).mp (List.getElem_mem idx.isLt)
  have hcirc : ∀ idx : Fin L.length, (q idx).1 ^ 2 + (q idx).2 ^ 2 = Real.sqrt (1 - h ^ 2) ^ 2 :=
    fun idx => facetCoord2_circle hs hn_u hh_pos hlt hnv₀ ((hS _).mp (hq_S idx).1)
  have hneq : ∀ idx : Fin L.length, (q idx).1 ≠ Real.sqrt (1 - h ^ 2) ∨ (q idx).2 ≠ 0 := by
    intro idx; by_contra hc; push Not at hc
    apply (hq_S idx).2
    apply facetCoord2_inj hs hnc hn_u hh_pos hlt hnv₀ ((hS _).mp (hq_S idx).1) hnv₀
    rw [facetCoord2_base hs hn_u hh_pos hlt hnv₀]
    exact Prod.ext hc.1 hc.2
  have hpw := facetRest_pairwise_gt hs hnc hc hball hF
  have hdec : ∀ i j : Fin L.length, i < j →
      (q j).2 / (Real.sqrt (1 - h ^ 2) - (q j).1) < (q i).2 / (Real.sqrt (1 - h ^ 2) - (q i).1) :=
    fun i j hij => List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hij
  have hsum_erase : ∀ g : Fin 11 → ℝ, ∑ i ∈ S.erase v₀, g i = ∑ idx : Fin L.length, g (L[idx.val]) := by
    intro g
    have h1 : (S.erase v₀).sum g = (L.map g).sum := by
      have hto : L.toFinset = S.erase v₀ := by
        ext y; simp only [List.mem_toFinset, mem_erase]
        rw [mem_facetRest hF, and_comm]
      rw [← hto, List.sum_toFinset _ (facetRest_nodup hF)]
    rw [h1]
    have hlist_sum : ∀ (M : List (Fin 11)), (M.map g).sum = ∑ idx : Fin M.length, g M[idx.val] := by
      intro M
      induction M with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        symm
        exact Fin.sum_univ_succ (fun idx : Fin (rest.length + 1) => g (a :: rest)[idx.val])
    exact hlist_sum L
  have hW_split : W v₀ + ∑ idx : Fin L.length, W (L[idx.val]) = 1 := by
    rw [← hsum_erase W, Finset.add_sum_erase S W hv₀S, hW_sum]
  have hdot_x : ∀ d : Dir, dot d (ofLp x) = ∑ i ∈ S, W i * dot d (p i) := by
    intro d
    simp only [dot, Fin.sum_univ_three, hx_dir, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hbase := facetCoord2_base hs hn_u hh_pos hlt hnv₀
  have hbase1 : dot e₁ (p v₀) = Real.sqrt (1 - h ^ 2) := congrArg Prod.fst hbase
  have hbase2 : dot e₂ (p v₀) = 0 := congrArg Prod.snd hbase
  have hzx1 : (facetCoord2 e₁ e₂ (ofLp x)).1 =
      W v₀ * Real.sqrt (1 - h ^ 2) + ∑ idx : Fin L.length, W (L[idx.val]) * (q idx).1 := by
    simp only [facetCoord2, hdot_x e₁]
    rw [← Finset.add_sum_erase S _ hv₀S, hsum_erase, hbase1]
    rfl
  have hzx2 : (facetCoord2 e₁ e₂ (ofLp x)).2 =
      ∑ idx : Fin L.length, W (L[idx.val]) * (q idx).2 := by
    simp only [facetCoord2, hdot_x e₂]
    rw [← Finset.add_sum_erase S _ hv₀S, hsum_erase, hbase2, mul_zero, zero_add]
    rfl
  obtain ⟨i, hi, a, b, c0, ha, hb, hc0, habc, hfx, hfy⟩ :=
    circle_fan_covers hr_pos hm q hcirc hneq hdec (hW_nn v₀) (fun idx => hW_nn _) hW_split hzx1 hzx2
  refine ⟨(v₀, L[i], L[i + 1]), mem_fanFromBase_iff.mpr ⟨i, hi, rfl⟩, a, b, c0, ⟨ha, hb, hc0⟩, habc, ?_⟩
  have hnx : dot n (ofLp x) = h := by
    rw [hdot_x n]
    have : ∑ j ∈ S, W j * dot n (p j) = ∑ j ∈ S, W j * h :=
      Finset.sum_congr rfl fun j hj => by rw [(hS j).mp hj]
    rw [this, ← Finset.sum_mul, hW_sum, one_mul]
  let rhs : Dir := fun k => a * p v₀ k + b * p (L[i]) k + c0 * p (L[i + 1]) k
  have hdot_rhs : ∀ d : Dir, dot d rhs = a * dot d (p v₀) + b * dot d (p (L[i])) + c0 * dot d (p (L[i + 1])) := by
    intro d; simp only [dot, rhs, Fin.sum_univ_three]; ring
  have he1_eq : dot e₁ (ofLp x) = dot e₁ rhs := by
    rw [hdot_rhs, hbase1]; exact hfx
  have he2_eq : dot e₂ (ofLp x) = dot e₂ rhs := by
    rw [hdot_rhs, hbase2, mul_zero, zero_add]; exact hfy
  have hn_eq : dot n (ofLp x) = dot n rhs := by
    rw [hdot_rhs, hnx, hnv₀, (hS _).mp (hq_S ⟨i, by omega⟩).1, (hS _).mp (hq_S ⟨i + 1, hi⟩).1]
    linear_combination -h * habc
  have hexp_x := onb_expand h11 h22 hn_u h12 h1n h2n (ofLp x)
  have hexp_r := onb_expand h11 h22 hn_u h12 h1n h2n rhs
  rw [he1_eq, he2_eq, hn_eq] at hexp_x
  intro k
  exact congrFun (hexp_x.trans hexp_r.symm) k

/-- Main theorem of `FacetFan.lean`: `hullFaces p` is a valid `BoundaryMesh p (hullFaces p)`. -/
theorem hullFaces_boundaryMesh {p : Configuration 11} (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    BoundaryMesh p (hullFaces p) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `supports`
    intro f hf
    obtain ⟨S, hF, hfS⟩ := (mem_hullFaces_iff p f).mp hf
    obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hF
    obtain ⟨hge, _⟩ := facet_height_bounds hs hnc hc hball hF.1 hn_u hle hS
    obtain ⟨_, hsub⟩ := facetFan_face_card_three hF hfS
    have h1 : dot (facetNormal p S hF) (p f.1) = facetHeight p S hF :=
      (hS f.1).mp (hsub (by simp [faceToFinset]))
    have h2 : dot (facetNormal p S hF) (p f.2.1) = facetHeight p S hF :=
      (hS f.2.1).mp (hsub (by simp [faceToFinset]))
    have h3 : dot (facetNormal p S hF) (p f.2.2) = facetHeight p S hF :=
      (hS f.2.2).mp (hsub (by simp [faceToFinset]))
    exact ⟨facetNormal p S hF, hn_u, h1.symm ▸ hc.trans_le hge, h2.trans h1.symm, h3.trans h1.symm,
      fun i => (hle i).trans_eq h1.symm⟩
  · -- `covers`
    intro x hx
    have hclosed : IsClosed (hull p) :=
      (Set.finite_range (fun i : Fin 11 => (toLp 2 (p i) : E3))).isCompact_convexHull ℝ |>.isClosed
    have hx_mem : x ∈ hull p := hclosed.closure_eq ▸ hx.1
    have hx_nint : x ∉ interior (hull p) := hx.2
    have h0_int : (0 : E3) ∈ interior (hull p) :=
      interior_mono hball (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hc))
    obtain ⟨f, t, hf_ne, hle_f, ht_ne, _, ht_mem, _, hx_t⟩ :=
      ActualSites.hull_boundary_in_contact_simplex (by simp) (fun i : Fin 11 => (toLp 2 (p i) : E3))
        ⟨0, h0_int⟩ hx_mem hx_nint
    let w : Dir := fun k => f (toLp 2 (fun j => if j = k then 1 else 0))
    have hf_eq : ∀ y : E3, f y = dot w (ofLp y) := by
      intro y
      have hy : y = (ofLp y 0) • (toLp 2 (fun j : Fin 3 => if j = 0 then (1 : ℝ) else 0) : E3) +
                    (ofLp y 1) • (toLp 2 (fun j : Fin 3 => if j = 1 then (1 : ℝ) else 0) : E3) +
                    (ofLp y 2) • (toLp 2 (fun j : Fin 3 => if j = 2 then (1 : ℝ) else 0) : E3) := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, smul_eq_mul, dot, w, Fin.sum_univ_three]
      ring
    have hw_ne : w ≠ 0 := by
      intro hz; apply hf_ne; ext y
      rw [hf_eq y, hz]; simp [dot]
    have hww : 0 < dot w w := (dot_self_pos_iff w).mpr hw_ne
    let r := Real.sqrt (dot w w)
    have hr : 0 < r := Real.sqrt_pos.mpr hww
    let n := smul3 r⁻¹ w
    have hn_u : dot n n = 1 := by
      simp only [n, dot_smul_left, dot_smul_right]
      have hsq : r ^ 2 = dot w w := Real.sq_sqrt hww.le
      field_simp [hr.ne']; linarith
    let h := r⁻¹ * f x
    have hle_n : ∀ i : Fin 11, dot n (p i) ≤ h := by
      intro i
      simp only [n, dot_smul_left, h]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
      have := hle_f i
      rw [hf_eq] at this
      exact this
    let A := Finset.univ.filter (fun i : Fin 11 => dot n (p i) = h)
    have hA_sub : (t : Set E3) ⊆ (fun i : Fin 11 => (toLp 2 (p i) : E3)) '' (A : Set (Fin 11)) := by
      intro v hv
      obtain ⟨i, rfl, hfi⟩ := ht_mem v hv
      refine ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩, rfl⟩
      simp only [n, dot_smul_left, h]
      congr 1
      rw [← hf_eq (toLp 2 (p i)), hfi]
    obtain ⟨v0, hv0⟩ := ht_ne
    obtain ⟨i0, hi0, _⟩ := hA_sub hv0
    obtain ⟨S, hFS, hAS⟩ := exists_facet_superset_of_support hnc hc hball hn_u hle_n
      (fun i => by simp [A]) ⟨i0, hi0⟩
    have hx_S : x ∈ convexHull ℝ ((fun i : Fin 11 => (toLp 2 (p i) : E3)) '' (S : Set (Fin 11))) :=
      convexHull_mono (hA_sub.trans (Set.image_mono (Finset.coe_subset.mpr hAS))) hx_t
    obtain ⟨face, hface_fan, hflat⟩ := facet_fan_covers hs hnc hc hball hFS hx_S
    exact ⟨face, (mem_hullFaces_iff p face).mpr ⟨S, hFS, hface_fan⟩, hflat⟩
  · -- `disjoint`
    intro x f hf g hg hflat_f hflat_g
    obtain ⟨Sf, hFf, hf_fan⟩ := (mem_hullFaces_iff p f).mp hf
    obtain ⟨Sg, hFg, hg_fan⟩ := (mem_hullFaces_iff p g).mp hg
    obtain ⟨a₁, b₁, c₁, ⟨ha₁, hb₁, hc₁⟩, hs₁, hxf⟩ := hflat_f
    obtain ⟨a₂, b₂, c₂, ⟨ha₂, hb₂, hc₂⟩, hs₂, hxg⟩ := hflat_g
    have hSeq : Sf = Sg := by
      obtain ⟨hnf, hlef, hSf⟩ := facetNormal_spec hFf
      obtain ⟨hng, hleg, hSg⟩ := facetNormal_spec hFg
      obtain ⟨hcf, hsubf⟩ := facetFan_face_card_three hFf hf_fan
      obtain ⟨hcg, hsubg⟩ := facetFan_face_card_three hFg hg_fan
      have hdot_mix : ∀ (n0 : Dir) (fa : Face) (a b c0 : ℝ),
          (∀ k, x k = a * p fa.1 k + b * p fa.2.1 k + c0 * p fa.2.2 k) →
          dot n0 x = a * dot n0 (p fa.1) + b * dot n0 (p fa.2.1) + c0 * dot n0 (p fa.2.2) := by
        intro n0 fa a b c0 hx'; simp only [dot, Fin.sum_univ_three, hx']; ring
      have hnx_f : dot (facetNormal p Sf hFf) x = facetHeight p Sf hFf := by
        rw [hdot_mix _ f a₁ b₁ c₁ hxf,
          (hSf f.1).mp (hsubf (by simp [faceToFinset])),
          (hSf f.2.1).mp (hsubf (by simp [faceToFinset])),
          (hSf f.2.2).mp (hsubf (by simp [faceToFinset]))]
        linear_combination facetHeight p Sf hFf * hs₁
      have hnx_g : dot (facetNormal p Sf hFf) x =
          a₂ * dot (facetNormal p Sf hFf) (p g.1) +
          b₂ * dot (facetNormal p Sf hFf) (p g.2.1) +
          c₂ * dot (facetNormal p Sf hFf) (p g.2.2) := hdot_mix _ g a₂ b₂ c₂ hxg
      have hslack : a₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.1)) +
                    b₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.2.1)) +
                    c₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.2.2)) = 0 := by
        linear_combination facetHeight p Sf hFf * hs₂ - hnx_f + hnx_g
      have h1nn : 0 ≤ a₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.1)) :=
        mul_nonneg ha₂.le (sub_nonneg.mpr (hlef g.1))
      have h2nn : 0 ≤ b₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.2.1)) :=
        mul_nonneg hb₂.le (sub_nonneg.mpr (hlef g.2.1))
      have h3nn : 0 ≤ c₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.2.2)) :=
        mul_nonneg hc₂.le (sub_nonneg.mpr (hlef g.2.2))
      have hg1 : dot (facetNormal p Sf hFf) (p g.1) = facetHeight p Sf hFf := by
        have hz : a₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.1)) = 0 := by linarith
        rcases mul_eq_zero.mp hz with h0 | h0
        · linarith
        · linarith
      have hg2 : dot (facetNormal p Sf hFf) (p g.2.1) = facetHeight p Sf hFf := by
        have hz : b₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.2.1)) = 0 := by linarith
        rcases mul_eq_zero.mp hz with h0 | h0
        · linarith
        · linarith
      have hg3 : dot (facetNormal p Sf hFf) (p g.2.2) = facetHeight p Sf hFf := by
        have hz : c₂ * (facetHeight p Sf hFf - dot (facetNormal p Sf hFf) (p g.2.2)) = 0 := by linarith
        rcases mul_eq_zero.mp hz with h0 | h0
        · linarith
        · linarith
      have hgsubf : faceToFinset g ⊆ Sf := by
        intro u hu; simp only [faceToFinset, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (hSf _).mpr hg1
        · exact (hSf _).mpr hg2
        · exact (hSf _).mpr hg3
      exact facet_eq_of_face_subset hs hnc hc hball hFf hFg hcg hgsubf hsubg
    subst hSeq
    obtain ⟨i₁, hi₁, rfl⟩ := mem_fanFromBase_iff.mp hf_fan
    obtain ⟨i₂, hi₂, rfl⟩ := mem_fanFromBase_iff.mp hg_fan
    by_cases heqi : i₁ = i₂
    · subst heqi; rfl
    · exfalso
      let v₀ := facetBase Sf hFf
      let n := facetNormal p Sf hFf
      let h := facetHeight p Sf hFf
      obtain ⟨hn_u, hle, hS⟩ := facetNormal_spec hFf
      obtain ⟨hge, hlt⟩ := facet_height_bounds hs hnc hc hball hFf.1 hn_u hle hS
      have hh_pos : 0 < h := hc.trans_le hge
      have hr_pos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hv₀S : v₀ ∈ Sf := facetBase_mem Sf hFf
      have hnv₀ : dot n (p v₀) = h := (hS v₀).mp hv₀S
      let e₁ := facetE1 p n h v₀
      let e₂ := facetE2 p n h v₀
      let L := facetRest p Sf hFf
      have hi₁' : i₁ + 1 < L.length := hi₁
      have hi₂' : i₂ + 1 < L.length := hi₂
      let q : Fin L.length → ℝ × ℝ := fun idx => facetCoord2 e₁ e₂ (p (L[idx.val]))
      have hq_S : ∀ idx : Fin L.length, L[idx.val] ∈ Sf ∧ L[idx.val] ≠ v₀ := fun idx =>
        (mem_facetRest hFf).mp (List.getElem_mem idx.isLt)
      have hcirc : ∀ idx : Fin L.length, (q idx).1 ^ 2 + (q idx).2 ^ 2 = Real.sqrt (1 - h ^ 2) ^ 2 :=
        fun idx => facetCoord2_circle hs hn_u hh_pos hlt hnv₀ ((hS _).mp (hq_S idx).1)
      have hneq : ∀ idx : Fin L.length, (q idx).1 ≠ Real.sqrt (1 - h ^ 2) ∨ (q idx).2 ≠ 0 := by
        intro idx; by_contra hc; push Not at hc
        apply (hq_S idx).2
        apply facetCoord2_inj hs hnc hn_u hh_pos hlt hnv₀ ((hS _).mp (hq_S idx).1) hnv₀
        rw [facetCoord2_base hs hn_u hh_pos hlt hnv₀]
        exact Prod.ext hc.1 hc.2
      have hpw := facetRest_pairwise_gt hs hnc hc hball hFf
      have hdec : ∀ i j : Fin L.length, i < j →
          (q j).2 / (Real.sqrt (1 - h ^ 2) - (q j).1) < (q i).2 / (Real.sqrt (1 - h ^ 2) - (q i).1) :=
        fun i j hij => List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hij
      have hbase := facetCoord2_base hs hn_u hh_pos hlt hnv₀
      have hbase1 : dot e₁ (p v₀) = Real.sqrt (1 - h ^ 2) := congrArg Prod.fst hbase
      have hbase2 : dot e₂ (p v₀) = 0 := congrArg Prod.snd hbase
      have hdot_mix : ∀ (d : Dir) (a b c0 : ℝ) (u₁ u₂ u₃ : Dir),
          (∀ k, x k = a * u₁ k + b * u₂ k + c0 * u₃ k) →
          dot d x = a * dot d u₁ + b * dot d u₂ + c0 * dot d u₃ := by
        intro d a b c0 u₁ u₂ u₃ hx'; simp only [dot, Fin.sum_univ_three, hx']; ring
      have hx1 : (facetCoord2 e₁ e₂ x).1 =
          a₁ * Real.sqrt (1 - h ^ 2) + b₁ * (q ⟨i₁, by omega⟩).1 + c₁ * (q ⟨i₁ + 1, hi₁'⟩).1 := by
        simp only [facetCoord2, q]
        rw [hdot_mix e₁ a₁ b₁ c₁ _ _ _ hxf, hbase1]
      have hy1 : (facetCoord2 e₁ e₂ x).2 =
          b₁ * (q ⟨i₁, by omega⟩).2 + c₁ * (q ⟨i₁ + 1, hi₁'⟩).2 := by
        simp only [facetCoord2, q]
        rw [hdot_mix e₂ a₁ b₁ c₁ _ _ _ hxf, hbase2, mul_zero, zero_add]
      have hx2 : (facetCoord2 e₁ e₂ x).1 =
          a₂ * Real.sqrt (1 - h ^ 2) + b₂ * (q ⟨i₂, by omega⟩).1 + c₂ * (q ⟨i₂ + 1, hi₂'⟩).1 := by
        simp only [facetCoord2, q]
        rw [hdot_mix e₁ a₂ b₂ c₂ _ _ _ hxg, hbase1]
      have hy2 : (facetCoord2 e₁ e₂ x).2 =
          b₂ * (q ⟨i₂, by omega⟩).2 + c₂ * (q ⟨i₂ + 1, hi₂'⟩).2 := by
        simp only [facetCoord2, q]
        rw [hdot_mix e₂ a₂ b₂ c₂ _ _ _ hxg, hbase2, mul_zero, zero_add]
      exact circle_fan_disjoint hr_pos q hcirc hneq hdec hi₁' hi₂' heqi
        ha₁ hb₁ hc₁ hs₁ ha₂ hb₂ hc₂ hs₂ hx1 hy1 hx2 hy2

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.tilt_supporting_plane
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.facet_normal_unique
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_nodup
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_all_triangles
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_boundaryMesh
