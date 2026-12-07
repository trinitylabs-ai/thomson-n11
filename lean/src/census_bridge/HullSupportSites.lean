import HullEdge
import census_bridge.HullFromRadius
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

namespace Thomson.DelaunayHandoff.ActualSites
open scoped Pointwise RealInnerProductSpace
open WithLp EuclideanSpace

/-- Every point of a supporting face in three dimensions is in the actual convex hull
of at most three affinely independent sites in that same plane. This also covers
polygonal supporting faces and points on a shared edge. -/
theorem supporting_face_three_sites {I E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (p : I → E) (f : E →ₗ[ℝ] ℝ) (hn : f ≠ 0) (c : ℝ)
    (hs : ∀ i, f (p i) ≤ c) (i : I) (hi : f (p i) = c)
    (x : E) (hx : x ∈ convexHull ℝ (Set.range p)) (he : f x = c) :
    ∃ t : Finset E, t.Nonempty ∧ t.card ≤ 3 ∧
      (∀ v ∈ t, ∃ j, p j = v ∧ f (p j) = c) ∧
      AffineIndependent ℝ ((↑) : t → E) ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  have hslice := DelaunayDistance.supporting_slice (Set.range p) f c
    (by rintro _ ⟨j,rfl⟩; exact hs j) (p i) ⟨i,rfl⟩ hi
  have hcx : x ∈ convexHull ℝ {v ∈ Set.range p | f v = c} :=
    hslice ▸ (show x ∈ {v ∈ convexHull ℝ (Set.range p) | f v = c} from ⟨hx,he⟩)
  let t := Caratheodory.minCardFinsetOfMemConvexHull hcx
  have ht : (t : Set E) ⊆ {v ∈ Set.range p | f v = c} :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hcx
  have hind : AffineIndependent ℝ ((↑) : t → E) := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hcx
  have hsub : vectorSpan ℝ (Set.range ((↑) : t → E)) ≤ LinearMap.ker f := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    change f ((a:E)-(b:E)) = 0
    rw [map_sub,(ht a.property).2,(ht b.property).2,sub_self]
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  have hle := Submodule.finrank_mono hsub
  have hcard := hind.card_le_finrank_succ
  rw [Fintype.card_coe] at hcard
  refine ⟨t, Caratheodory.minCardFinsetOfMemConvexHull_nonempty hcx, by omega, ?_, hind,
    Caratheodory.mem_minCardFinsetOfMemConvexHull hcx⟩
  intro v hv
  obtain ⟨⟨j,rfl⟩,hj⟩ := ht hv
  exact ⟨j,rfl,hj⟩


private lemma actual_inner (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪v,w⟫ = dot (ofLp v) (ofLp w) := by
  change dotProduct (ofLp w) (star (ofLp v)) = _
  unfold dotProduct dot
  apply Finset.sum_congr rfl
  intro i _
  change (ofLp w) i * (ofLp v) i = (ofLp v) i * (ofLp w) i
  exact mul_comm _ _

/-- At every attaining pole of a nonnegative covering height, the cap center's
orthogonal projection onto the contact plane belongs to a simplex of at most
three actual contact sites. No previously registered Delaunay fan is assumed. -/
theorem cap_center_in_three_site_hull (p : Configuration 11) {r : ℝ}
    (hr : CoveringRadius.HasRadius p r) (hc : 0 ≤ Real.cos (r*Real.pi/180))
    (y : Fin 3 → ℝ) (hy : dot y y = 1)
    (att : ∀ j, dot y (p j) ≤ Real.cos (r*Real.pi/180)) :
    ∃ t : Finset (EuclideanSpace ℝ (Fin 3)), t.Nonempty ∧ t.card ≤ 3 ∧
      (∀ v ∈ t, ∃ j, toLp 2 (p j) = v ∧ dot y (p j) = Real.cos (r*Real.pi/180)) ∧
      AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3)) ∧
      (Real.cos (r*Real.pi/180)) • toLp 2 y ∈ convexHull ℝ (t : Set _) := by
  classical
  let c := Real.cos (r*Real.pi/180)
  let n : EuclideanSpace ℝ (Fin 3) := toLp 2 y
  let g : Fin 11 → EuclideanSpace ℝ (Fin 3) := fun i => toLp 2 (p i)
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (innerSL ℝ n).toLinearMap
  have eval (v : EuclideanSpace ℝ (Fin 3)) : f v = dot y (ofLp v) := actual_inner n v
  have nn : f n = 1 := (eval n).trans hy
  have fn : f ≠ 0 := by intro z; rw [z] at nn; norm_num at nn
  have unit : ‖n‖ = 1 := by
    have e : ‖n‖^2 = 1 := (real_inner_self_eq_norm_sq n).symm.trans nn
    nlinarith [norm_nonneg n]
  have inside : c • n ∈ convexHull ℝ (Set.range g) := by
    apply physical_hull_contains hr
    simp [Metric.mem_closedBall,norm_smul,unit,Real.norm_eq_abs,abs_of_nonneg hc,c]
  obtain ⟨j,hj⟩ := hr.2.2.1 y hy
  have hgj : f (g j) = c := (eval (g j)).trans (le_antisymm (att j) hj)
  have plane : f (c • n) = c := by rw [map_smul, nn, smul_eq_mul,mul_one]
  obtain ⟨t,h1,h2,h3,h4,h5⟩ := supporting_face_three_sites (by simp) g f fn c
    (fun i => (eval (g i)).le.trans (att i)) j hgj _ inside plane
  refine ⟨t,h1,h2,?_,h4,h5⟩
  intro v hv
  obtain ⟨k,hk,he⟩ := h3 v hv
  exact ⟨k,hk,(eval (g k)).symm.trans he⟩


/-- At a boundary point of the actual three-dimensional hull, separation supplies
the supporting plane, even where several facets meet. -/
theorem hull_boundary_in_contact_simplex {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (p : I → E) (full : (interior (convexHull ℝ (Set.range p))).Nonempty)
    {x : E} (hx : x ∈ convexHull ℝ (Set.range p))
    (bd : x ∉ interior (convexHull ℝ (Set.range p))) :
    ∃ (f : E →ₗ[ℝ] ℝ) (t : Finset E), f ≠ 0 ∧ (∀ j, f (p j) ≤ f x) ∧
      t.Nonempty ∧ t.card ≤ 3 ∧ (∀ v ∈ t, ∃ i, p i = v ∧ f (p i) = f x) ∧
      AffineIndependent ℝ ((↑) : t → E) ∧ x ∈ convexHull ℝ (t : Set E) := by
  obtain ⟨f,fn,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (Set.range p)) bd full
  have le_all (j : I) : f (p j) ≤ f x := hs _ (subset_convexHull ℝ _ ⟨j,rfl⟩)
  have fn' : f.toLinearMap ≠ 0 := by
    intro z
    apply fn
    ext v
    exact LinearMap.congr_fun z v
  have hit : ∃ i, f (p i) = f x := by
    by_contra! h
    have inside : convexHull ℝ (Set.range p) ⊆ {v | f v < f x} :=
      convexHull_min (by rintro _ ⟨j,rfl⟩; exact lt_of_le_of_ne (le_all j) (h j))
        (convex_halfSpace_lt f.toLinearMap.isLinear (f x))
    exact (lt_irrefl (f x)) (show f x < f x from inside hx)
  obtain ⟨i,hi⟩ := hit
  obtain ⟨t,ht⟩ := supporting_face_three_sites dim p f.toLinearMap fn' (f x) le_all i hi x hx rfl
  exact ⟨f.toLinearMap,t,fn',le_all,ht⟩

/-- Every positive ray hits a triangle (or edge or vertex) of actual sites all
on one supporting plane. The set of sites may depend on the ray; this theorem
does not choose a consistent triangulation of a nontriangular face. -/
theorem ray_in_supporting_simplex {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (p : I → E) (ps : ∀ i, ‖p i‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    (ball : Metric.closedBall 0 c ⊆ convexHull ℝ (Set.range p))
    {y : E} (hy : ‖y‖ = 1) :
    ∃ (r : ℝ) (f : E →ₗ[ℝ] ℝ) (t : Finset E), 0 < r ∧ f ≠ 0 ∧
      (∀ j, f (p j) ≤ f (r • y)) ∧ t.Nonempty ∧ t.card ≤ 3 ∧
      (∀ v ∈ t, ∃ i, p i = v ∧ f (p i) = f (r • y)) ∧
      AffineIndependent ℝ ((↑) : t → E) ∧ r • y ∈ convexHull ℝ (t : Set E) := by
  classical
  let K := convexHull ℝ (Set.range p)
  let q := fun z : ℝ => Real.exp z • y
  have cts : Continuous q := Real.continuous_exp.smul continuous_const
  have s0 : (q ⁻¹' K).Nonempty := by
    refine ⟨Real.log c, ball ?_⟩
    simp [Metric.mem_closedBall,q,Real.exp_log hc,norm_smul,hy,Real.norm_eq_abs,abs_of_pos hc]
  have K1 : K ⊆ Metric.closedBall 0 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    simpa [Metric.mem_closedBall] using ps i
  have sc : q ⁻¹' K ≠ Set.univ := by
    intro full
    have two : Real.log 2 ∈ q ⁻¹' K := by rw [full]; trivial
    have twole := K1 two
    change dist (Real.exp (Real.log 2) • y) 0 ≤ 1 at twole
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at twole
    norm_num [norm_smul,Real.norm_eq_abs,hy] at twole
  obtain ⟨v,hv⟩ := nonempty_frontier_iff.mpr ⟨s0,sc⟩
  have hbd := cts.frontier_preimage_subset K hv
  change q v ∈ closure K ∧ q v ∉ interior K at hbd
  have closedK : IsClosed K := (Set.finite_range p).isCompact_convexHull ℝ |>.isClosed
  rw [closedK.closure_eq] at hbd
  have zero : (0:E) ∈ interior K := interior_mono ball (Metric.ball_subset_interior_closedBall
    (Metric.mem_ball_self hc))
  obtain ⟨f,t,h⟩ := hull_boundary_in_contact_simplex dim p ⟨0,zero⟩ hbd.1 hbd.2
  exact ⟨Real.exp v,f,t,Real.exp_pos v,h⟩

/-- Radius and sphere hypotheses refer to the original eleven points, without
an assigned graph or a preselected collection of hull faces. -/
theorem physical_ray_in_supporting_simplex (p : Configuration 11) (hp : OnUnitSphere p)
    {R : ℝ} (hr : CoveringRadius.HasRadius p R) (pos : 0 < Real.cos (R*Real.pi/180))
    (y : EuclideanSpace ℝ (Fin 3)) (hy : ‖y‖ = 1) :
    ∃ (r : ℝ) (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
      (t : Finset (EuclideanSpace ℝ (Fin 3))), 0 < r ∧ f ≠ 0 ∧
      (∀ j, f (toLp 2 (p j)) ≤ f (r • y)) ∧ t.Nonempty ∧ t.card ≤ 3 ∧
      (∀ v ∈ t, ∃ i, toLp 2 (p i) = v ∧ f (toLp 2 (p i)) = f (r • y)) ∧
      AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3)) ∧ r • y ∈ convexHull ℝ (t : Set _) := by
  apply ray_in_supporting_simplex (by simp) (fun i => toLp 2 (p i)) _ pos (physical_hull_contains hr) hy
  intro i
  let v : EuclideanSpace ℝ (Fin 3) := toLp 2 (p i)
  have unit : dot (p i) (p i) = 1 := by simpa [dot,pow_two] using hp i
  have eqnorm : ‖v‖^2 = 1 := (real_inner_self_eq_norm_sq v).symm.trans ((actual_inner v v).trans unit)
  change ‖v‖ ≤ 1
  nlinarith [norm_nonneg v]
end Thomson.DelaunayHandoff.ActualSites
#print axioms Thomson.DelaunayHandoff.ActualSites.supporting_face_three_sites
#print axioms Thomson.DelaunayHandoff.ActualSites.cap_center_in_three_site_hull

#print axioms Thomson.DelaunayHandoff.ActualSites.hull_boundary_in_contact_simplex
#print axioms Thomson.DelaunayHandoff.ActualSites.ray_in_supporting_simplex

#print axioms Thomson.DelaunayHandoff.ActualSites.physical_ray_in_supporting_simplex
