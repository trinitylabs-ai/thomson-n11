import MidpointGeometry
import Mathlib.Analysis.Convex.Combination

namespace Thomson.DelaunayDistance
open Finset

/-- Equality in a supporting hyperplane commutes with a convex hull. -/
theorem supporting_slice {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Set V) (f : V →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ x ∈ s, f x ≤ c)
    (y : V) (hy : y ∈ s) (fy : f y = c) :
    {x ∈ convexHull ℝ s | f x = c} = convexHull ℝ {x ∈ s | f x = c} := by
  classical
  ext x
  constructor
  · rintro ⟨hx, fx⟩
    obtain ⟨I, _, w, z, h0, h1, hz, hzsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hf : (∑ i, w i * f (z i)) = c := by
      simpa [map_sum] using (congrArg f hzsum).trans fx
    have hsum : (∑ i, w i * (c - f (z i))) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, hf, sub_self]
    have zero (i : I) (hi : f (z i) ≠ c) : w i = 0 := by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (h0 j) (sub_nonneg.mpr (h _ (hz j))))).mp hsum i (Finset.mem_univ _)
      exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr (Ne.symm hi))
    let z' : I → V := fun i => if f (z i) = c then z i else y
    apply mem_convexHull_of_exists_fintype w z' h0 h1
    · intro i
      by_cases hi : f (z i) = c
      · simpa [z', hi] using (show z i ∈ {z ∈ s | f z = c} from ⟨hz i, hi⟩)
      · simpa [z', hi] using (show y ∈ {z ∈ s | f z = c} from ⟨hy, fy⟩)
    · rw [← hzsum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : f (z i) = c
      · simp [z', hi]
      · simp [zero i hi]
  · intro hx
    refine ⟨(convexHull_mono (fun z hz => hz.1)) hx, ?_⟩
    obtain ⟨I, _, w, z, h0, h1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    rw [← hsum, map_sum]
    simp_rw [map_smul, fun i => (hz i).2, smul_eq_mul]
    rw [← Finset.sum_mul, h1, one_mul]

def dotFunctional (w : Site) : Site →ₗ[ℝ] ℝ where
  toFun := dot3 w
  map_add' a b := by simp [dot3, mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    change (∑ i, w i * (a * b i)) = a * ∑ i, w i * b i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Any boundary-face triangulation that retains the edges of the original
convex hull retains this exposed segment. No general-position assumption. -/
theorem segment_of_strict_sites {I : Type*} (p : I → Site)
    (unit : ∀ i, dot3 (p i) (p i) = 1) (i j : I)
    (hs : ∀ k, i ≠ k → k ≠ j →
        dot3 (p i) (p k) + dot3 (p k) (p j) < 1 + dot3 (p i) (p j)) :
    let f := dotFunctional (fun t => p i t + p j t)
    let c := 1 + dot3 (p i) (p j)
    (∀ k, f (p k) ≤ c) ∧
    {x ∈ convexHull ℝ (Set.range p) | f x = c} = segment ℝ (p i) (p j) := by
  classical
  dsimp only
  let f := dotFunctional (fun t => p i t + p j t)
  let c := 1 + dot3 (p i) (p j)
  have formula (k : I) : f (p k) = dot3 (p i) (p k) + dot3 (p k) (p j) := by
    change (∑ t, (p i t + p j t) * p k t) = _
    rw [symmetric3 (p k) (p j)]
    simp [dot3, add_mul, Finset.sum_add_distrib]
  have fi : f (p i) = c := by rw [formula, unit]
  have fj : f (p j) = c := by rw [formula, unit]; dsimp [c]; ring
  have hle (k : I) : f (p k) ≤ c := by
    by_cases hi : i = k
    · subst k; exact fi.le
    by_cases hj : k = j
    · subst k; exact fj.le
    rw [formula]
    exact (hs k hi hj).le
  refine ⟨hle, ?_⟩
  change {x ∈ convexHull ℝ (Set.range p) | f x = c} = _
  have sup := supporting_slice (Set.range p) f c (by rintro x ⟨k, rfl⟩; exact hle k)
    (p i) (show p i ∈ Set.range p from ⟨i, rfl⟩) fi
  rw [sup]
  have hpair : {x ∈ Set.range p | f x = c} = ({p i, p j} : Set Site) := by
    ext x
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      by_cases he : i = k
      · subst k; simp
      by_cases hj : k = j
      · subst k; simp
      exfalso
      have hlt := hs k he hj
      rw [← formula] at hlt
      exact (ne_of_lt hlt) hk
    · rintro (hi | hj)
      · subst x; exact ⟨⟨i, rfl⟩, fi⟩
      · change x = p j at hj
        subst x; exact ⟨⟨j, rfl⟩, fj⟩
  rw [hpair, convexHull_pair]

#print axioms supporting_slice
#print axioms segment_of_strict_sites
end Thomson.DelaunayDistance
