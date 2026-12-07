import RadiusCover
import PairDotGeometry
import Mathlib

namespace Thomson.CoveringRadius
noncomputable section

/-- The pole defining the largest empty cap really exists for every actual configuration. -/
theorem radius_attained (p : Configuration 11) (hs : OnUnitSphere p) :
    ∃ r : ℝ, HasRadius p r := by
  classical
  let un : (Finset.univ : Finset (Fin 11)).Nonempty := Finset.univ_nonempty
  let m (q : Configuration 1) := Finset.univ.sup' un (fun i : Fin 11 => dot (q 0) (p i))
  have continuous_m : Continuous m := by
    dsimp [m]
    apply Continuous.finset_sup'_apply
    intro i _
    unfold dot
    fun_prop
  have one {y : Fin 3 → ℝ} (unit : dot y y = 1) :
      (fun _ : Fin 1 => y) ∈ separatedSet 1 1 := by
    refine ⟨fun _ => ?_, fun i j h => False.elim (h (Subsingleton.elim i j))⟩
    simpa [dot, pow_two] using unit
  have seed : dot (p 0) (p 0) = 1 := by simpa [dot,pow_two] using hs 0
  obtain ⟨q,hq,small⟩ := (isCompact_separatedSet 1 1).exists_isMinOn
    ⟨fun _ : Fin 1 => p 0, one seed⟩ continuous_m.continuousOn
  have u := (mem_separatedSet.mp hq).1 0
  have hdot : dot (q 0) (q 0)=1 := by simpa [dot,pow_two] using u
  have pick (v : Configuration 1) : ∃ i : Fin 11, m v = dot (v 0) (p i) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' un (fun i : Fin 11 => dot (v 0) (p i))
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := pick q
  have limits : |m q| ≤ 1 := by
    rw [hi]
    exact PairDot.abs_dot_le_one u (hs i)
  have hm := abs_le.mp limits
  let r := Real.arccos (m q) * 180 / Real.pi
  have pos := Real.pi_pos
  have hc : Real.cos (r*Real.pi/180) = m q := by
    have ha : r * Real.pi / 180 = Real.arccos (m q) := by
      dsimp [r]
      field_simp
    rw [ha,Real.cos_arccos hm.1 hm.2]
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (Real.arccos_nonneg _) (by norm_num)) pos.le
  · dsimp [r]
    apply (div_le_iff₀ pos).mpr
    linarith [Real.arccos_le_pi (m q)]
  · intro y hy
    obtain ⟨j,hj⟩ := pick (fun _ : Fin 1 => y)
    refine ⟨j,?_⟩
    rw [hc,← hj]
    exact (isMinOn_iff.mp small) _ (one hy)
  · refine ⟨q 0,hdot,?_⟩
    intro j
    rw [hc]
    exact Finset.le_sup' (fun i : Fin 11 => dot (q 0) (p i)) (Finset.mem_univ j)

/-- The external price tables imply a physical radius on the asserted side of the cutoff,
including attainability; there is no extra existence hypothesis about a cap center. -/
theorem finite_radius_for_competitor {U : ℝ} (caps : CapChain.PhysicalPrices U) (rows : PhysicalRows U)
    (p : Configuration 11) (hs : OnUnitSphere p) (hn : NoCollisions p) (st : Stationary p)
    (hu : energy p ≤ U) : ∃ r : ℝ, HasRadius p r ∧ r < 103/2 := by
  obtain ⟨r,hr⟩ := radius_attained p hs
  exact ⟨r,hr,competitive_radius caps rows p hu hs hn st hr⟩
end
end Thomson.CoveringRadius
#print axioms Thomson.CoveringRadius.radius_attained
#print axioms Thomson.CoveringRadius.finite_radius_for_competitor
