import N11ShellChart
import Mathlib

namespace N11ArchiveKernel
open Thomson ThomsonN11ChartData ThomsonN11Stationarity
noncomputable section

/-- Policy row 227, whose 11 raw binary64 vectors are normalized independently. -/
def raw (i : Fin 11) : Fin 3 → ℝ := match i.val with
  | 0 => ![(8952540078323727 / 18014398509481984 : ℝ), (-2589016574873015 / 4503599627370496 : ℝ), (5854965213495273 / 9007199254740992 : ℝ)]
  | 1 => ![(-6906454937568491 / 288230376151711744 : ℝ), (-2245493517151785 / 2251799813685248 : ℝ), (-2552486078446109 / 36028797018963968 : ℝ)]
  | 2 => ![(-4926932719771909 / 9007199254740992 : ℝ), (-1638966487987053 / 4503599627370496 : ℝ), (-3395221929214245 / 4503599627370496 : ℝ)]
  | 3 => ![(-7894060946250477 / 9007199254740992 : ℝ), (2025557985030687 / 4503599627370496 : ℝ), (-6199225227208169 / 36028797018963968 : ℝ)]
  | 4 => ![(1207284110743455 / 2251799813685248 : ℝ), (28479834130653 / 70368744177664 : ℝ), (3336165524610053 / 4503599627370496 : ℝ)]
  | 5 => ![(-1720761970228981 / 2251799813685248 : ℝ), (-4650348811331435 / 9007199254740992 : ℝ), (6964925330992091 / 18014398509481984 : ℝ)]
  | 6 => ![(-5368659836306303 / 2305843009213693952 : ℝ), (9001538931211745 / 9007199254740992 : ℝ), (2548668520268529 / 72057594037927936 : ℝ)]
  | 7 => ![(-8009785705449125 / 18014398509481984 : ℝ), (5107182004216471 / 18014398509481984 : ℝ), (7653080729141321 / 9007199254740992 : ℝ)]
  | 8 => ![(8390295804546879 / 9007199254740992 : ℝ), (5813607438063445 / 18014398509481984 : ℝ), (-6043928346144525 / 36028797018963968 : ℝ)]
  | 9 => ![(1378034821797683 / 2251799813685248 : ℝ), (-2148567084739953 / 4503599627370496 : ℝ), (-5681601607179385 / 9007199254740992 : ℝ)]
  | _ => ![(1357431905180333 / 18014398509481984 : ℝ), (8590812918380021 / 18014398509481984 : ℝ), (-7887868306497963 / 9007199254740992 : ℝ)]

def normSq (i : Fin 11) : ℝ := ∑ k : Fin 3, raw i k ^ 2
def dotP (i : Fin 11) : ℝ := ∑ k : Fin 3, raw i k * N11Shell.P i k
def corrected (i : Fin 11) (k : Fin 3) : ℝ := raw i k / Real.sqrt (normSq i)

private theorem dataRow (i : Fin 11) :
    0 < normSq i ∧ 0 < dotP i ∧
    (1 - (1 / 10 ^ 15 : ℝ)^2 / 2)^2 * normSq i ≤ (dotP i)^2 := by
  fin_cases i <;> norm_num [normSq, dotP, raw, N11Shell.P, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

theorem corrected_unit : OnUnitSphere corrected := by
  intro i
  change (∑ k : Fin 3, (raw i k / Real.sqrt (normSq i)) ^ 2) = 1
  simp_rw [div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt (dataRow i).1.le]
  exact div_self (dataRow i).1.ne'

theorem corrected_close (i : Fin 11) :
    sqDistance (corrected i) (N11Shell.P i) ≤ (1 / 10 ^ 15 : ℝ)^2 := by
  obtain ⟨hn,hd,hq⟩ := dataRow i
  have hp := Real.sqrt_pos.2 hn
  have hc : 0 ≤ (1 - (1 / 10 ^ 15 : ℝ)^2 / 2) := by norm_num
  have hh : ((1 - (1 / 10 ^ 15 : ℝ)^2 / 2)*Real.sqrt (normSq i))^2 ≤ dotP i ^2 := by
    rw [mul_pow,Real.sq_sqrt hn.le]
    exact hq
  have hdot : 1 - (1 / 10 ^ 15 : ℝ)^2 / 2 ≤ dotP i / Real.sqrt (normSq i) := by
    apply (le_div_iff₀ hp).mpr
    exact le_of_sq_le_sq hh hd.le
  have hsum : (∑ k : Fin 3, corrected i k * N11Shell.P i k) = dotP i / Real.sqrt (normSq i) := by
    unfold corrected dotP
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]
  rw [sqDistance_eq_of_unit _ _ (corrected_unit i) (N11Shell.P_unit i),hsum]
  linarith

/-- An actual O(3) matrix and permutation register the source within a closed product chord ball. -/
def RegisteredChord (y : Configuration 11) (r : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ), ColumnsOrthonormal B ∧
    ∑ i : Fin 11, sqDistance (lin B (y (σ i))) (corrected i) ≤ r^2

/-- A product-geodesic witness consists of one actual registration and its eleven signed angle bounds. -/
def RegisteredAngle (y : Configuration 11) (r : ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ) (β : Fin 11 → ℝ),
    ColumnsOrthonormal B ∧
    (∀ i, (∑ k : Fin 3, lin B (y (σ i)) k * corrected i k) = Real.cos (β i)) ∧
    ∑ i : Fin 11, (β i)^2 ≤ r^2

theorem angle_to_chord {y : Configuration 11} (hy : OnUnitSphere y)
    {r : ℝ} (h : RegisteredAngle y r) : RegisteredChord y r := by
  obtain ⟨σ,B,β,hB,hβ,hr⟩ := h
  refine ⟨σ,B,hB,le_trans (Finset.sum_le_sum (fun i _ => ?_)) hr⟩
  apply sqDistance_le_angle_sq _ _ _ (corrected_unit i) _ (hβ i)
  exact (sqNorm_lin B hB (y (σ i))).trans (hy (σ i))

theorem local_registered_energy :
    ∃ zstar : Parameters,
      (∀ j, |zstar j - center j| ≤ 1 / 10 ^ 18) ∧ Stationary (configuration zstar) ∧
      (40596450508190605 : ℝ) / 10 ^ 15 ≤ energy (configuration zstar) ∧
      energy (configuration zstar) ≤ (40596450508190606 : ℝ) / 10 ^ 15 ∧
      ∀ (y : Configuration 11) (r : ℝ), OnUnitSphere y → 0 ≤ r →
        r + 1 / 10 ^ 15 + 1 / 10 ^ 6 ≤ 1 / 2000 →
        RegisteredChord y r → energy (configuration zstar) ≤ energy y := by
  obtain ⟨zstar,ht,_,hst,hlo,hhi,_,_,_,hlocal,_⟩ := n11_root_basin
  refine ⟨zstar,ht,hst,hlo,hhi,?_⟩
  intro y r hy hr hsmall reg
  obtain ⟨σ,B,hB,hs⟩ := reg
  let y' := rotate B (y ∘ σ)
  have hy' : OnUnitSphere y' := onUnitSphere_rotate B hB _ (fun i => hy (σ i))
  have each (j : Fin 11) : sqDistance (y' j) (corrected j) ≤ r^2 := by
    have nonneg (i : Fin 11) : 0 ≤ sqDistance (y' i) (corrected i) :=
      Finset.sum_nonneg (fun k _ => sq_nonneg (y' i k - corrected i k))
    exact (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ j)).trans hs
  have near (j : Fin 11) : sqDistance (y' j) (N11Shell.P j) ≤ (r+1/10^15)^2 :=
    sqDistance_triangle _ _ _ r (1/10^15) hr (by norm_num) (each j) (corrected_close j)
  have hand := hlocal y' hy' N11Shell.alignPerm N11Shell.alignB N11Shell.alignB_orth (fun i => by
    have hor := sqDistance_lin N11Shell.alignB N11Shell.alignB_orth (y' (N11Shell.alignPerm i)) (N11Shell.P (N11Shell.alignPerm i))
    have hal : sqDistance (lin N11Shell.alignB (y' (N11Shell.alignPerm i))) (N11Shell.refCfg i)
                   ≤ (r+1/10^15)^2 := by
      simpa only [N11Shell.refCfg,hor] using (near (N11Shell.alignPerm i))
    have ht' := sqDistance_triangle _ _ _ (r+1/10^15) (1/10^6) (by positivity) (by positivity)
      hal (N11Shell.ref_close i)
    exact ht'.trans (pow_le_pow_left₀ (by positivity) hsmall 2))
  simpa only [y',energy_rotate B hB,energy_reindex] using hand

theorem actual_registered_core :
    ∃ zstar : Parameters,
      (∀ j, |zstar j - center j| ≤ 1 / 10 ^ 18) ∧ Stationary (configuration zstar) ∧
      (40596450508190605 : ℝ) / 10 ^ 15 ≤ energy (configuration zstar) ∧
      energy (configuration zstar) ≤ (40596450508190606 : ℝ) / 10 ^ 15 ∧
      ∀ y : Configuration 11, OnUnitSphere y →
        (RegisteredAngle y (498999999999 / 10 ^ 15) ∨ RegisteredChord y (498999999999 / 10 ^ 15)) →
        energy (configuration zstar) ≤ energy y := by
  obtain ⟨zstar,ht,hc,lo,hi,localBound⟩ := local_registered_energy
  refine ⟨zstar,ht,hc,lo,hi,?_⟩
  intro y hy h
  exact localBound y _ hy (by norm_num) (by norm_num) (h.elim (angle_to_chord hy) id)

/-- The same bound for the root specified by its exact chart equations and isolating cube. -/
theorem registered_core_for_isolated_root {zstar : Parameters}
    (hz : zstar ∈ N11Root.cube N11Root.rT)
    (hg : ∀ i : Fin 19, N11Root.E.g (IJet.ext zstar) i = 0)
    (y : Configuration 11) (hy : OnUnitSphere y)
    (hreg : RegisteredAngle y (498999999999 / 10 ^ 15) ∨
            RegisteredChord y (498999999999 / 10 ^ 15)) :
    energy (configuration zstar) ≤ energy y := by
  obtain ⟨w, hw, _, _, _, henergy⟩ := actual_registered_core
  have hwOuter : w ∈ N11Root.cube N11Root.rO :=
    fun j => (hw j).trans (by norm_num [N11Root.rO])
  have hcompare : energy (configuration zstar) ≤ energy (configuration w) := by
    rw [N11Root.energy_eq, N11Root.energy_eq]
    have hterm : 0 ≤ N11Root.kO * ∑ i : Fin 19, (w i - zstar i)^2 :=
      mul_nonneg N11Root.kO_facts.2.1.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact (le_add_of_nonneg_right hterm).trans (N11Root.outer_growth hz hg hwOuter)
  exact hcompare.trans (henergy y hy hreg)

/-- Sum of the squared principal angles after a single common registration. -/
def angleSqAtPose (y : Configuration 11) (σ : Equiv.Perm (Fin 11))
    (B : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 11, (Real.arccos (∑ k : Fin 3, lin B (y (σ i)) k * corrected i k)) ^ 2

/-- All squared product-angle distances to the archived center under O(3) and relabeling. -/
def orbitAngleSquares (y : Configuration 11) : Set ℝ :=
  ⋃ σ : Equiv.Perm (Fin 11), angleSqAtPose y σ '' {B | ColumnsOrthonormal B}

private theorem orthogonalFrames_compact :
    IsCompact {B : Fin 3 → Fin 3 → ℝ | ColumnsOrthonormal B} := by
  let box : Set (Fin 3 → Fin 3 → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {B : Fin 3 → Fin 3 → ℝ | ColumnsOrthonormal B} := by
    simp only [ColumnsOrthonormal, Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  refine hbox.of_isClosed_subset hclosed ?_
  intro B hB i _ j _
  have hsq : (B i j) ^ 2 ≤ 1 := calc
    _ ≤ ∑ k : Fin 3, (B k j) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (B k j)) (Finset.mem_univ i)
    _ = 1 := by simpa [pow_two] using hB j j
  exact ⟨by nlinarith only [hsq, sq_nonneg (B i j + 1)],
         by nlinarith only [hsq, sq_nonneg (B i j - 1)]⟩

/-- A closed bound on the quotient distance supplies an actual aligning pose,
including when its distance is exactly the requested radius. -/
theorem registeredAngle_of_inf {y : Configuration 11} (hy : OnUnitSphere y) {r : ℝ}
    (hr : sInf (orbitAngleSquares y) ≤ r ^ 2) : RegisteredAngle y r := by
  classical
  have hc : IsCompact (orbitAngleSquares y) := by
    unfold orbitAngleSquares
    exact isCompact_iUnion fun σ =>
      orthogonalFrames_compact.image (by unfold angleSqAtPose lin; fun_prop)
  have hn : (orbitAngleSquares y).Nonempty := by
    exact ⟨angleSqAtPose y (Equiv.refl _) N11Shell.alignB,
      Set.mem_iUnion.mpr ⟨Equiv.refl _, N11Shell.alignB, N11Shell.alignB_orth, rfl⟩⟩
  obtain ⟨σ, B, hB, hmin⟩ := Set.mem_iUnion.mp (hc.sInf_mem hn)
  let β (i : Fin 11) := Real.arccos (∑ k : Fin 3, lin B (y (σ i)) k * corrected i k)
  refine ⟨σ, B, β, hB, ?_, hmin.le.trans hr⟩
  intro i
  have hdot := abs_le.mp (PairDot.abs_dot_le_one
    ((sqNorm_lin B hB (y (σ i))).trans (hy (σ i))) (corrected_unit i))
  exact (Real.cos_arccos hdot.1 hdot.2).symm

/-- Physical root core with the quotient product-angle distance used by the ledger. -/
theorem quotient_angle_core_for_isolated_root {zstar : Parameters}
    (hz : zstar ∈ N11Root.cube N11Root.rT)
    (hg : ∀ i : Fin 19, N11Root.E.g (IJet.ext zstar) i = 0)
    (y : Configuration 11) (hy : OnUnitSphere y)
    (hd : sInf (orbitAngleSquares y) ≤ (498999999999 / 10 ^ 15 : ℝ) ^ 2) :
    energy (configuration zstar) ≤ energy y :=
  registered_core_for_isolated_root hz hg y hy (Or.inl (registeredAngle_of_inf hy hd))

/-- A single admissible stationary root realizes the lower bound on the entire
closed physical core, including configurations on the quotient-angle boundary. -/
theorem physical_root_core :
    ∃ zstar : Parameters, zstar ∈ N11Root.cube N11Root.rT ∧
      (∀ i : Fin 19, N11Root.E.g (IJet.ext zstar) i = 0) ∧
      OnUnitSphere (configuration zstar) ∧ NoCollisions (configuration zstar) ∧
      Stationary (configuration zstar) ∧
      ∀ y : Configuration 11, OnUnitSphere y →
        sInf (orbitAngleSquares y) ≤ (498999999999 / 10 ^ 15 : ℝ) ^ 2 →
        energy (configuration zstar) ≤ energy y := by
  obtain ⟨zstar, hz, hg⟩ := N11Root.root_exists
  let C := N11Root.certOf zstar hz hg
  exact ⟨zstar, hz, hg, C.root_admissible.1, C.root_admissible.2, C.root_stationary,
    quotient_angle_core_for_isolated_root hz hg⟩

end
end N11ArchiveKernel
#print axioms N11ArchiveKernel.corrected_close
#print axioms N11ArchiveKernel.angle_to_chord
#print axioms N11ArchiveKernel.local_registered_energy
#print axioms N11ArchiveKernel.actual_registered_core
#print axioms N11ArchiveKernel.registered_core_for_isolated_root
#print axioms N11ArchiveKernel.registeredAngle_of_inf
#print axioms N11ArchiveKernel.quotient_angle_core_for_isolated_root
#print axioms N11ArchiveKernel.physical_root_core

