import census_bridge.triangulation.TrackB.SchlegelInterior
import census_bridge.triangulation.TrackB.SchlegelBoundary

/-!
# Track B, Step 5b: Euler's Formula (`V - E + F = 2`) via Schlegel Projection

Combines `SchlegelCore`, `SchlegelInterior`, and `SchlegelBoundary` to prove
Condition 4b of `SimplicialSphere 11 (listToTriangulation (hullFaces p))`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration WithLp Finset
open scoped RealInnerProductSpace

/-- Condition 4b of `SimplicialSphere`: Euler's formula `11 - E + F = 2` for `hullFaces p`. -/
theorem hullFaces_euler {p : Configuration 11}
    (hs : OnUnitSphere p) (hnc : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    (11 : ℤ) - ((edges (listToTriangulation (hullFaces p))).card : ℤ) +
      ((listToTriangulation (hullFaces p)).card : ℤ) = 2 := by
  classical
  obtain ⟨sd⟩ := exists_schlegelData hs hnc hc hball
  set F := listToTriangulation (hullFaces p)
  set S₀ := sd.S₀
  have hF₀ : IsFacet p S₀ := sd.hF₀
  set F₀ : Finset (Finset (Fin 11)) := sd.F₀
  have hF₀_sub : F₀ ⊆ F := sd.F₀_sub
  have hF₀_card : F₀.card = S₀.card - 2 := sd.F₀_card
  set π₂ : Fin 11 → ℝ × ℝ := sd.π₂
  have hdet_ne_zero := schlegel_det2_ne_zero hs hnc hc hball sd
  have hsum_int := schlegel_sum_interior hs hnc hc hball sd
  have hsum_bd := schlegel_sum_boundary hs hnc hc hball sd
  have htri_pi : ∀ t ∈ F, ∑ v ∈ t, triAngle π₂ t v = Real.pi := by
    intro t htF
    have hc3 : t.card = 3 := hullFaces_all_triangles t htF
    obtain ⟨a, b, c0, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    exact sum_triAngle_eq_pi rfl (hdet_ne_zero _ htF a b c0 rfl hab hac hbc)
  have hLHS : ∑ t ∈ F \ F₀, ∑ v ∈ t, triAngle π₂ t v = ((F.card - F₀.card : ℕ) : ℝ) * Real.pi := by
    rw [Finset.sum_congr rfl (fun t ht => htri_pi t (mem_sdiff.mp ht).1),
      Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr hF₀_sub]
  have hswap : ∀ G : Finset (Finset (Fin 11)),
      ∑ t ∈ G, ∑ v ∈ t, triAngle π₂ t v =
      ∑ v : Fin 11, ∑ t ∈ G.filter (fun t => v ∈ t), triAngle π₂ t v := by
    intro G
    calc ∑ t ∈ G, ∑ v ∈ t, triAngle π₂ t v
        = ∑ t ∈ G, ∑ v : Fin 11, if v ∈ t then triAngle π₂ t v else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ v : Fin 11, ∑ t ∈ G, if v ∈ t then triAngle π₂ t v else 0 := Finset.sum_comm
      _ = ∑ v : Fin 11, ∑ t ∈ G.filter (fun t => v ∈ t), triAngle π₂ t v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_filter]
  have hRHS : ∑ t ∈ F \ F₀, ∑ v ∈ t, triAngle π₂ t v =
      (F₀.card : ℝ) * Real.pi + ((11 - S₀.card : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hswap (F \ F₀)]
    have hsplit : (Finset.univ : Finset (Fin 11)) = S₀ ∪ (Finset.univ \ S₀) := by
      ext v; simp [em]
    have hdisj : Disjoint S₀ (Finset.univ \ S₀) := Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ v ∈ S₀, ∑ t ∈ (F \ F₀).filter (fun t => v ∈ t), triAngle π₂ t v =
        (F₀.card : ℝ) * Real.pi := by
      rw [Finset.sum_congr rfl hsum_bd]
      have hzero_out : ∀ v ∈ Finset.univ \ S₀, ∑ t ∈ F₀.filter (fun t => v ∈ t), triAngle π₂ t v = 0 := by
        intro v hv
        have hv_not : v ∉ S₀ := (mem_sdiff.mp hv).2
        have hemp : F₀.filter (fun t => v ∈ t) = ∅ := by
          ext t; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro ht0 hvt
          simp only [F₀, SchlegelData.F₀, List.mem_toFinset, List.mem_map] at ht0
          obtain ⟨f, hf, rfl⟩ := ht0
          exact hv_not ((facetFan_face_card_three hF₀ hf).2 hvt)
        rw [hemp, Finset.sum_empty]
      have hfull : ∑ v ∈ S₀, ∑ t ∈ F₀.filter (fun t => v ∈ t), triAngle π₂ t v =
          ∑ v : Fin 11, ∑ t ∈ F₀.filter (fun t => v ∈ t), triAngle π₂ t v := by
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hzero_out, add_zero]
      rw [hfull, ← hswap F₀, Finset.sum_congr rfl (fun t ht => htri_pi t (hF₀_sub ht)),
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ Finset.univ \ S₀, ∑ t ∈ (F \ F₀).filter (fun t => v ∈ t), triAngle π₂ t v =
        ((11 - S₀.card : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [Finset.sum_congr rfl (fun v hv => hsum_int v (mem_sdiff.mp hv).2),
        Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S₀),
        Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
  -- Cancel `Real.pi > 0` to get `F.card = 18`!
  have hF_eq : ((F.card - F₀.card : ℕ) : ℝ) = (F₀.card : ℝ) + 2 * ((11 - S₀.card : ℕ) : ℝ) := by
    have heq := hLHS.symm.trans hRHS
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have : ((F.card - F₀.card : ℕ) : ℝ) * Real.pi =
        ((F₀.card : ℝ) + 2 * ((11 - S₀.card : ℕ) : ℝ)) * Real.pi := by linarith
    exact mul_right_cancel₀ hpi this
  have hF_nat : F.card - F₀.card = F₀.card + 2 * (11 - S₀.card) := by exact_mod_cast hF_eq
  have hF₀_le : F₀.card ≤ F.card := Finset.card_le_card hF₀_sub
  have hS₀_le : S₀.card ≤ 11 := by
    calc S₀.card ≤ (Finset.univ : Finset (Fin 11)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 11 := Finset.card_fin 11
  have hS₀_ge : 3 ≤ S₀.card := hF₀.1
  have hF_18 : F.card = 18 := by omega
  have hdc := hullFaces_double_counting hs hnc hc hball
  change 3 * F.card = 2 * (edges F).card at hdc
  have hE_27 : (edges F).card = 27 := by omega
  change (11 : ℤ) - ((edges F).card : ℤ) + (F.card : ℤ) = 2
  omega


end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hullFaces_euler
