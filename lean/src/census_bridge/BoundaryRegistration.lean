import census_bridge.HullFromRadius
import census_bridge.RadiusAttained
import census_bridge.AttainingTriFace
import Mathlib.Topology.Connected.Clopen

namespace Thomson.DelaunayHandoff.BoundaryRegistration
open ThreePhysicalGraphs
open scoped RealInnerProductSpace
open WithLp

abbrev E3 := EuclideanSpace ℝ (Fin 3)
def hull (p : Configuration 11) : Set E3 :=
  convexHull ℝ (Set.range fun i => (toLp 2 (p i) : E3))

private theorem norm_from_unit (x : Dir) (hx : dot x x = 1) :
    ‖(toLp 2 x : E3)‖ = 1 := by
  have h : ‖(toLp 2 x : E3)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change (∑ i, x i * x i) = 1
    exact hx
  nlinarith [norm_nonneg (toLp 2 x : E3)]

/-- Every positive ray meets the boundary of the actual finite hull. -/
theorem ray_hits_hull_frontier (p : Configuration 11) (hs : OnUnitSphere p)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hr' : r ≤ 103/2)
    (y : Dir) (hy : dot y y = 1) :
    ∃ t : ℝ, 0 < t ∧ t • (toLp 2 y : E3) ∈ frontier (hull p) := by
  let c := Real.cos (r * Real.pi / 180)
  have hc : 0 < c := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos, mul_nonneg hr.1 Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr hr') Real.pi_pos.le]
  have nh := norm_from_unit y hy
  have hK : hull p ⊆ Metric.closedBall (0:E3) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    have hi : dot (p i) (p i) = 1 := by simpa [dot,pow_two] using hs i
    simpa [Metric.mem_closedBall,norm_from_unit (p i) hi]
  let f (s : ℝ) : E3 := (c + |s|) • (toLp 2 y : E3)
  have hcont : Continuous f := (continuous_const.add continuous_abs).smul continuous_const
  have h0 : (0:ℝ) ∈ f ⁻¹' hull p := by
    apply ActualSites.physical_hull_contains hr
    simp [f,Metric.mem_closedBall,norm_smul,nh,abs_of_pos hc,c]
  have h2 : (2:ℝ) ∉ f ⁻¹' hull p := by
    intro hh
    have h := hK hh
    change f 2 ∈ Metric.closedBall (0:E3) 1 at h
    simp [f,Metric.mem_closedBall,norm_smul,nh] at h
    linarith [(abs_le.mp h).2]
  obtain ⟨s,hs'⟩ := nonempty_frontier_iff.mpr
    (show (f ⁻¹' hull p).Nonempty ∧ f ⁻¹' hull p ≠ Set.univ from
      ⟨⟨0,h0⟩,fun h => h2 (h ▸ Set.mem_univ _)⟩)
  exact ⟨_,add_pos_of_pos_of_nonneg hc (abs_nonneg s), hcont.frontier_preimage_subset _ hs'⟩

/-- A flat triangle, with weights summing to one; edges belong to the closed case. -/
def flat (p : Configuration 11) (f : Face) (z : Dir) (strict : Bool) : Prop :=
  ∃ a b c : ℝ, (if strict then 0<a ∧ 0<b ∧ 0<c else 0≤a ∧ 0≤b ∧ 0≤c) ∧
    a+b+c=1 ∧ ∀ k, z k = a*p f.1 k+b*p f.2.1 k+c*p f.2.2 k

/-- Flat polygon facets may be triangulated; other sites may tie for support height. -/
structure BoundaryMesh (p : Configuration 11) (fs : List Face) : Prop where
  supports : ∀ f ∈ fs, support p f
  covers : ∀ x ∈ frontier (hull p), ∃ f ∈ fs, flat p f (ofLp x) false
  disjoint : ∀ x f, f ∈ fs → ∀ g, g ∈ fs → flat p f x true → flat p g x true → f = g

private theorem dot_mix {n y v₁ v₂ v₃ : Dir} {a b c : ℝ}
    (h : ∀ k, y k = a*v₁ k+b*v₂ k+c*v₃ k) :
    dot n y=a*dot n v₁+b*dot n v₂+c*dot n v₃ := by
  simp only [dot,Fin.sum_univ_three,h]
  ring

private theorem mass_le {p : Configuration 11} {f g : Face} (hf : support p f)
    {y : Dir} {a b c d e k : ℝ} (hd : 0≤d) (he : 0≤e) (hk : 0≤k)
    (hf' : ∀ i, y i=a*p f.1 i+b*p f.2.1 i+c*p f.2.2 i)
    (hg' : ∀ i, y i=d*p g.1 i+e*p g.2.1 i+k*p g.2.2 i) :
    a+b+c ≤ d+e+k := by
  obtain ⟨n,_,h,hs,ht,upper⟩ := hf
  have first := dot_mix (n:=n) hf'
  rw [hs,ht] at first
  have second := dot_mix (n:=n) hg'
  apply le_of_mul_le_mul_right (a := dot n (p f.1)) _ h
  nlinarith only [first,second,mul_le_mul_of_nonneg_left (upper g.1) hd,
    mul_le_mul_of_nonneg_left (upper g.2.1) he,mul_le_mul_of_nonneg_left (upper g.2.2) hk]

/-- Positivity of support height forces two cone expansions of one ray to hit
the same flat point, even if the two supporting planes coincide. -/
theorem physical_of_mesh {p : Configuration 11} {fs : List Face}
    (mesh : BoundaryMesh p fs) (hs : OnUnitSphere p) (hn : NoCollisions p)
    (cap : ∀ i j : Fin 11, i < j → dot (p i) (p j) ≤ 5667263/10000000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hr' : r ≤ 103/2) : physical p fs := by
  refine ⟨hs,hn,mesh.supports,?_,?_,cap,r,hr,hr'⟩
  · intro y hy
    obtain ⟨t,ht,front⟩ := ray_hits_hull_frontier p hs hr hr' y hy
    obtain ⟨f,hf,a,b,c,hpos,_,h⟩ := mesh.covers _ front
    obtain ⟨ha,hb,hc⟩ : 0≤a ∧ 0≤b ∧ 0≤c := hpos
    refine ⟨f,hf,a/t,b/t,c/t,⟨by positivity,by positivity,by positivity⟩,?_⟩
    intro k
    have hk : t*y k = _ := h k
    field_simp [ht.ne']
    linarith only [hk]
  · intro y _ f hf g hg h₁ h₂
    obtain ⟨a,b,c,abc,x⟩ := h₁
    obtain ⟨d,e,k,dek,z⟩ := h₂
    obtain ⟨a0,b0,c0⟩ : 0<a ∧ 0<b ∧ 0<c := abc
    obtain ⟨d0,e0,k0⟩ : 0<d ∧ 0<e ∧ 0<k := dek
    have mass := le_antisymm (mass_le (mesh.supports f hf) d0.le e0.le k0.le x z)
      (mass_le (mesh.supports g hg) a0.le b0.le c0.le z x)
    have s : 0 < a+b+c := by positivity
    apply mesh.disjoint (fun i => y i/(a+b+c)) f hf g hg
    · refine ⟨a/(a+b+c),b/(a+b+c),c/(a+b+c),⟨by positivity,by positivity,by positivity⟩,?_,?_⟩
      · field_simp [s.ne']
      · intro i; field_simp [s.ne']; linarith only [x i]
    · refine ⟨d/(a+b+c),e/(a+b+c),k/(a+b+c),⟨by positivity,by positivity,by positivity⟩,?_,?_⟩
      · field_simp [s.ne']; linarith only [mass]
      · intro i; field_simp [s.ne']; linarith only [z i]

end Thomson.DelaunayHandoff.BoundaryRegistration
#print axioms Thomson.DelaunayHandoff.BoundaryRegistration.ray_hits_hull_frontier
#print axioms Thomson.DelaunayHandoff.BoundaryRegistration.physical_of_mesh
