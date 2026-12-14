import CapCeil.CapHighChk2
import CapCeil.CapHighConf

/-! # High-dot cap window: the theorem (Claude, 2026-12-12)

Every configuration of eleven distinct unit vectors whose largest pair dot `m` satisfies
`1023/1250 ≤ m < 1` has energy at least `U + 10⁻⁶`, `U = 40596450508190617/10¹⁵` (row `w13` of
`CapChain.Prices`). Kernel-checked three-point certificate (Fourier-matrix SOS of degree 4), the
Coulomb minorant `q ≤ 1/√(2-2t)` on `[-1,1)` and the shifted minorant `q + gap ≤ 1/√(2-2t)` on `[1023/1250, 1)`. -/

namespace Thomson.CapHigh
open Finset Thomson.Sem Thomson.Recip
open Thomson.StarInst (V3 dot3)

theorem pev_PyL (q : List ℚ) (y : ℝ) : pev (PyL q) y = 1 - y * pev q (1 - y ^ 2 / 2) := by
  simp only [PyL, pev_padd, pev_pscale, pev_pmul, pev_pcomp, pev]; push_cast; ring

theorem pev_qs (t : ℝ) : pev qsL t = gapQ + pev qL t := by
  simp only [qsL, pev_padd, pev]; ring

theorem kernel_minorant (t : ℝ) (h1 : -1 ≤ t) (h2 : t < 1) : pev qL t ≤ 1 / Real.sqrt (2 - 2 * t) := by
  set y := Real.sqrt (2 - 2 * t)
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : y ^ 2 = 2 - 2 * t := Real.sq_sqrt (by linarith)
  have hyle : y ≤ 2 := by nlinarith
  have hc := coverOK_sound (PyL qL) kCells 0 2 kcov y (by push_cast; linarith) (by push_cast; linarith)
  rw [pev_PyL, show 1 - y ^ 2 / 2 = t by rw [hy2]; ring] at hc
  rw [le_div_iff₀ hy0]; nlinarith

theorem high_minorant (t : ℝ) (h1 : 1023 / 1250 ≤ t) (h2 : t < 1) :
    (gapQ : ℝ) + pev qL t ≤ 1 / Real.sqrt (2 - 2 * t) := by
  set y := Real.sqrt (2 - 2 * t)
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : y ^ 2 = 2 - 2 * t := Real.sq_sqrt (by linarith)
  have hyup : (2 - 2 * (1023 / 1250 : ℚ) : ℝ) ≤ (yupQ : ℝ) ^ 2 ∧ (0 : ℝ) ≤ yupQ := by exact_mod_cast yup_ok
  have hyle : y ≤ yupQ := by
    by_contra hc; push_neg at hc
    have : (yupQ : ℝ) ^ 2 < y ^ 2 := by nlinarith [hyup.2]
    push_cast at hyup; nlinarith [hyup.1]
  have hc := coverOK_sound (PyL qsL) hCells 0 yupQ hcov y (by push_cast; linarith) hyle
  rw [pev_PyL, show 1 - y ^ 2 / 2 = t by rw [hy2]; ring, pev_qs] at hc
  rw [le_div_iff₀ hy0]; nlinarith

theorem half_pairs (g : Fin 11 → Fin 11 → ℝ) (hg : ∀ a b, g a b = g b a) :
    (∑ p : Fin 11 × Fin 11, if p.1 ≠ p.2 then g p.1 p.2 else 0) = 2 * ∑ i : Fin 11, ∑ j : Fin 11, if i < j then g i j else 0 := by
  rw [Fintype.sum_prod_type]
  have hp : ∀ i j : Fin 11, (if i ≠ j then g i j else 0) = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  simp_rw [hp, Finset.sum_add_distrib]
  rw [two_mul]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [hg]

theorem lam_sum_eq : ∑ i ∈ range 8, ((lamL.getD i 0 : ℚ) : ℝ) = ((lamL.sum : ℚ) : ℝ) := by
  rw [← Rat.cast_sum]; congr 1

/-- **Row `w13` of the cap chain.** -/
theorem high_dot (p : Thomson.Configuration 11) (m : ℝ) (hs : Thomson.OnUnitSphere p) (hc : Thomson.NoCollisions p)
    (hm : Thomson.CapChain.IsMaxDot p m) (h1 : 1023 / 1250 ≤ m) (h2 : m < 1) :
    (1 / 1000000 : ℝ) ≤ Thomson.energy p - 40596450508190617 / 1000000000000000 := by
  have hx : ∀ i, dot3 (p i) (p i) = 1 := fun i => by simpa [dot3, sq] using hs i
  have hpb := pair_bound p hx triple_chk sos_sq mf_sq add_chk wA_nonneg leg_one lam_nonneg
  have hT := TT_symm p
  -- the energy as a sum over pairs
  have hd : ∀ i j, Thomson.sqDistance (p i) (p j) = 2 - 2 * TT p i j := by
    intro i j
    have hi := hs i; have hj := hs j
    simp only [Thomson.sqDistance, TT, dot3, Fin.sum_univ_three] at *; nlinarith
  have hE : Thomson.energy p = ∑ i : Fin 11, ∑ j : Fin 11, if i < j then 1 / Real.sqrt (2 - 2 * TT p i j) else 0 := by
    unfold Thomson.energy; simp only [hd]
  -- pairwise minorant
  have hlt : ∀ i j : Fin 11, i < j → TT p i j < 1 := fun i j hij =>
    Thomson.dot_lt_one (hs i) (hs j) (hc i j (ne_of_lt hij))
  have hge : ∀ i j : Fin 11, -1 ≤ TT p i j := fun i j => (abs_le.mp (abs_dot_le _ _ (hx i) (hx j))).1
  have hdiff : ∀ i j : Fin 11, 0 ≤ (if i < j then 1 / Real.sqrt (2 - 2 * TT p i j) else 0) -
      (if i < j then pev qL (TT p i j) else 0) := by
    intro i j; split_ifs with h
    · linarith [kernel_minorant _ (hge i j) (hlt i j h)]
    · simp
  obtain ⟨⟨i0, j0, hij0, hm0⟩, _⟩ := hm
  have hT0 : TT p i0 j0 = m := hm0
  have hgap : (gapQ : ℝ) ≤ (if i0 < j0 then 1 / Real.sqrt (2 - 2 * TT p i0 j0) else 0) -
      (if i0 < j0 then pev qL (TT p i0 j0) else 0) := by
    rw [if_pos hij0, if_pos hij0, hT0]; linarith [high_minorant m h1 h2]
  have hsum : (gapQ : ℝ) ≤ ∑ i : Fin 11, ∑ j : Fin 11, ((if i < j then 1 / Real.sqrt (2 - 2 * TT p i j) else 0) -
      (if i < j then pev qL (TT p i j) else 0)) := by
    calc (gapQ : ℝ) ≤ _ := hgap
      _ ≤ ∑ j : Fin 11, ((if i0 < j then 1 / Real.sqrt (2 - 2 * TT p i0 j) else 0) - (if i0 < j then pev qL (TT p i0 j) else 0)) :=
          Finset.single_le_sum (f := fun j => (if i0 < j then 1 / Real.sqrt (2 - 2 * TT p i0 j) else 0) -
            (if i0 < j then pev qL (TT p i0 j) else 0)) (fun j _ => hdiff i0 j) (Finset.mem_univ j0)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j : Fin 11, ((if i < j then 1 / Real.sqrt (2 - 2 * TT p i j) else 0) -
            (if i < j then pev qL (TT p i j) else 0))) (fun i _ => Finset.sum_nonneg (fun j _ => hdiff i j)) (Finset.mem_univ i0)
  have hhalf := half_pairs (fun a b => pev qL (TT p a b)) (fun a b => by show pev qL (TT p a b) = pev qL (TT p b a); rw [hT])
  have hPS : PS (TT p) (pev qL) = 2 * ∑ i : Fin 11, ∑ j : Fin 11, if i < j then pev qL (TT p i j) else 0 := by
    unfold PS; exact hhalf
  simp only [Finset.sum_sub_distrib] at hsum
  have har : ((40596450508190617 / 1000000000000000 + 1 / 1000000 : ℚ) : ℝ) ≤
      ((55 / 3 * (CQ - errQ) - 11 / 2 * lamL.sum + gapQ : ℚ) : ℝ) := by exact_mod_cast arith_ok
  push_cast at har
  rw [lam_sum_eq] at hpb
  push_cast at hpb
  rw [hE]
  linarith

end Thomson.CapHigh
