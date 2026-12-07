import Mathlib
import N11RootFacts

/-!
# N=11 root: the local certificate as a theorem (step 7-6)

`local_certificate_exists` produces a `ThomsonN11Stationarity.LocalCertificate`
with no hypotheses: for the actual chart energy
`z ↦ Thomson.energy (configuration z)`

* there is a critical point `zstar` within `10^-18` of the chart center
  (root 327: Banach fixed point of the preconditioned gradient map), and
* on the cube of radius `19/20000` the energy grows at least like
  `k |z - zstar|²` (broad 332: third-derivative variation of `Uᵀ Hess U`,
  diagonal dominance, with Codex's congruence matrix `U`).

All numerical input is checked by the Lean kernel (`decide +kernel`) in
`N11RootKernel*.lean`.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet ThomsonN11ChartData ThomsonN11Stationarity

noncomputable section

/-! ### Matrices -/

def Rm : Matrix (Fin 19) (Fin 19) ℝ := fun i j => matR Rinv i j
def Um : Matrix (Fin 19) (Fin 19) ℝ := fun i j => matR cong i j
def Vm : Matrix (Fin 19) (Fin 19) ℝ := fun i j => matR congInv i j
def Hcm : Matrix (Fin 19) (Fin 19) ℝ := fun i j => E.h (ext ThomsonN11ChartData.center) i j

theorem K_val : (Kfix : ℝ) / (S : ℝ) = 1 / 2 := by norm_num [Kfix, S]

theorem inj_left_factor {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : Function.Injective (A * B).mulVec) : Function.Injective A.mulVec := by
  have hU : IsUnit (A * B) := Matrix.mulVec_injective_iff_isUnit.mp h
  obtain ⟨C, hC⟩ := hU.exists_right_inv
  have h1 : A * (B * C) = 1 := by rw [← Matrix.mul_assoc]; exact hC
  have h2 : (B * C) * A = 1 := mul_eq_one_comm.mp h1
  intro v w hvw
  have h3 := congrArg (B * C).mulVec hvw
  simpa [Matrix.mulVec_mulVec, h2] using h3

theorem surj_left_factor {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : Function.Injective (A * B).mulVec) (u : Fin n → ℝ) : ∃ w, A.mulVec w = u := by
  have hU : IsUnit (A * B) := Matrix.mulVec_injective_iff_isUnit.mp h
  obtain ⟨C, hC⟩ := hU.exists_right_inv
  refine ⟨(B * C).mulVec u, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hC, Matrix.one_mulVec]

/-! ### Root 327: a critical point in the tiny cube -/

theorem contraction_row {z : Parameters} (hz : z ∈ cube rT) (i : Fin 19) :
    ∑ j : Fin 19, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 19, Rm i k * E.h (ext z) k j|
      ≤ 1 / 2 := by
  have h : ∑ j ∈ Finset.range 19, |(if (i : ℕ) = j then (1 : ℝ) else 0)
      - ∑ k ∈ Finset.range 19, matR Rinv i k * E.h (ext z) k j| ≤ (Kfix : ℝ) / (S : ℝ) :=
    contraction_sound contraction_ok (E.h (ext z))
      (fun k j hk hj => hess_mem (tinyOK hz) hk hj) i.val i.isLt
  rw [K_val] at h
  have e := fin_row_sum (matR Rinv) (E.h (ext z)) i
  simp only [Rm]
  rw [e]
  exact h

def Khalf : NNReal := ⟨1 / 2, by norm_num⟩

theorem Khalf_coe : (Khalf : ℝ) = 1 / 2 := rfl

theorem Khalf_lt : Khalf < 1 := by
  rw [← NNReal.coe_lt_coe, Khalf_coe]
  norm_num

theorem rT_nonneg : (0 : ℝ) ≤ rT := by norm_num [rT]
theorem rB_nonneg : (0 : ℝ) ≤ rB := by norm_num [rB]

theorem center_mem (r : ℝ) (hr : 0 ≤ r) : ThomsonN11ChartData.center ∈ cube r := by
  intro j
  rw [sub_self, abs_zero]
  exact hr

theorem Rm_injective : Function.Injective (matCLM Rm) := by
  have hA : Function.Injective (Rm * Hcm).mulVec := by
    apply injective_of_rowsum _ (1 / 2) (by norm_num)
    intro i
    have h := contraction_row (center_mem rT rT_nonneg) i
    simpa only [Matrix.mul_apply, Hcm] using h
  have h := inj_left_factor _ _ hA
  intro v w hvw
  apply h
  simpa [matCLM, Matrix.toLin'_apply] using hvw

theorem root_exists :
    ∃ zs : Parameters, zs ∈ cube rT ∧ ∀ i : Fin 19, E.g (ext zs) i = 0 := by
  have hLip := newton_lipschitz E Rm ThomsonN11ChartData.center rT Khalf
    (fun z hz => E_exact_tiny hz)
    (fun z hz i => by rw [Khalf_coe]; exact contraction_row hz i)
  have heta : (0 : ℝ) ≤ (etaFix : ℝ) / (S : ℝ) := by norm_num [etaFix, S]
  have hshift : ‖matCLM Rm (gradMap E ThomsonN11ChartData.center)‖
      ≤ (etaFix : ℝ) / (S : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg heta).mpr (fun i => ?_)
    rw [Real.norm_eq_abs, matCLM_apply]
    have h : |∑ j ∈ Finset.range 19,
        matR Rinv i j * E.g (ext ThomsonN11ChartData.center) j| ≤ (etaFix : ℝ) / (S : ℝ) :=
      shift_sound shift_ok (E.g (ext ThomsonN11ChartData.center))
        (fun j hj => grad_mem centerOK hj) i.val i.isLt
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => matR Rinv i j * E.g (ext ThomsonN11ChartData.center) j) 19] at h
    exact h
  have hbudget : (etaFix : ℝ) / (S : ℝ) + (Khalf : ℝ) * rT ≤ rT := by
    rw [Khalf_coe]
    norm_num [etaFix, S, rT]
  obtain ⟨zs, ⟨hzs, hg⟩, -⟩ := ThomsonBoxRoot.closedCube_unique_root (gradMap E) (matCLM Rm)
    Rm_injective ThomsonN11ChartData.center rT _ Khalf rT_nonneg Khalf_lt hLip hshift hbudget
  exact ⟨zs, hzs, fun i => congrFun hg i⟩

theorem critical_of_grad {zs : Parameters} (hzs : zs ∈ cube rT)
    (hg : ∀ i : Fin 19, E.g (ext zs) i = 0) : ChartCritical zs := by
  intro u
  have hIn : InCube zs := fun j => le_trans (hzs j) (by norm_num [rT, radius])
  have h1 := chartEnergy_line_hasDerivAt zs u hIn
  have h2 := (E_exact_tiny hzs).1 (ext u)
  have hsum : ∑ i ∈ Finset.range 19, E.g (ext zs) i * ext u i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h0 : E.g (ext zs) i = 0 := hg ⟨i, Finset.mem_range.mp hi⟩
    rw [h0, zero_mul]
  rw [hsum] at h2
  have hfun : (fun t : ℝ => Thomson.energy (configuration (zs + t • u)))
      = fun t : ℝ => E.v (ext zs + t • ext u) := by
    funext t
    rw [energy_eq, ext_line]
    rfl
  rw [hfun] at h1
  exact h1.unique h2

/-! ### Broad 332: uniform convexity on the cube of radius 19/20000 -/

/-- The congruence `Uᵀ Hess U` at chart parameters `z`. -/
def Mz (z : Parameters) (i j : ℕ) : ℝ := congR 19 cong (E.h (ext z)) i j
/-- Bound for `|(Uᵀ (∂_k Hess) U)_ij|` on the broad cube. -/
def Wk (k i j : ℕ) : ℝ := (matZ (nth [] varLits k) i j : ℝ) / (S : ℝ)
/-- The diagonal-dominance margin. -/
def mu : ℝ := (mFix : ℝ) / (S : ℝ)
/-- The quadratic growth coefficient. -/
def kR : ℝ := (kFix : ℝ) / (S : ℝ)
/-- Upper bound for `Σ U_ij²`. -/
def FR : ℝ := (Ffix : ℝ) / (S : ℝ)

theorem congR_symm (n : ℕ) (U : List (List Int)) (H : ℕ → ℕ → ℝ) (hH : ∀ a b, H a b = H b a)
    (i j : ℕ) : congR n U H i j = congR n U H j i := by
  unfold congR
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by
    rw [hH a b]
    ring))

theorem varSum_cast (i j : ℕ) :
    (varSum 19 varLits i j : ℝ) / (S : ℝ) = ∑ k ∈ Finset.range 19, Wk k i j := by
  unfold varSum Wk
  rw [sumRangeInt_cast, Finset.sum_div]

theorem Mz_variation {z : Parameters} (hz : z ∈ cube rB) {i j : ℕ} (hi : i < 19)
    (hj : j < 19) :
    |Mz z i j - Mz ThomsonN11ChartData.center i j|
      ≤ rB * ((varSum 19 varLits i j : ℝ) / (S : ℝ)) := by
  rw [varSum_cast]
  exact cong_variation E cong ThomsonN11ChartData.center rB Wk
    (fun z hz => E_exact_broad hz)
    (fun z hz k hk a b ha hb =>
      var_sound (var_ok_all k hk) (fun a b => E.t (ext z) a b k)
        (fun a b ha hb => third_mem (broadOK hz) k ha hb) ha hb)
    z hz (center_mem rB rB_nonneg) i j hi hj

theorem Mc_margin (i : ℕ) (hi : i < 19) :
    mu + rB * ((varSum 19 varLits i i : ℝ) / (S : ℝ))
      + ∑ j ∈ Finset.range 19, (if j = i then (0 : ℝ) else
          |Mz ThomsonN11ChartData.center i j| + rB * ((varSum 19 varLits i j : ℝ) / (S : ℝ)))
      ≤ Mz ThomsonN11ChartData.center i i := by
  have h := margins_sound margins_ok (by norm_num [rDen]) (Mz ThomsonN11ChartData.center)
    (fun i j hi hj => mem_congEntry (E.h (ext ThomsonN11ChartData.center))
      (fun a b ha hb => hess_mem centerOK ha hb) hi hj) i hi
  have e : (rNum : ℝ) / (rDen : ℝ) = rB := by norm_num [rNum, rDen, rB]
  rw [e] at h
  exact h

theorem Mz_dom {z : Parameters} (hz : z ∈ cube rB) (i : ℕ) (hi : i < 19) :
    mu + ∑ j ∈ Finset.range 19, (if j = i then (0 : ℝ) else |Mz z i j|) ≤ Mz z i i := by
  have hm := Mc_margin i hi
  have hii := abs_le.mp (Mz_variation hz hi hi)
  have hsum : ∑ j ∈ Finset.range 19, (if j = i then (0 : ℝ) else |Mz z i j|)
      ≤ ∑ j ∈ Finset.range 19, (if j = i then (0 : ℝ) else
          |Mz ThomsonN11ChartData.center i j| + rB * ((varSum 19 varLits i j : ℝ) / (S : ℝ))) := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    by_cases h : j = i
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      have hv := Mz_variation hz hi (Finset.mem_range.mp hj)
      have ht := abs_sub_abs_le_abs_sub (Mz z i j) (Mz ThomsonN11ChartData.center i j)
      linarith
  linarith [hii.1]

theorem uinv_inj : Function.Injective (Um * Vm).mulVec := by
  apply injective_of_rowsum _ (1 / 2) (by norm_num)
  intro i
  have h : ∑ j ∈ Finset.range 19, |(if (i : ℕ) = j then (1 : ℝ) else 0)
      - ∑ k ∈ Finset.range 19, matR cong i k * matR congInv k j| ≤ (Kfix : ℝ) / (S : ℝ) :=
    contraction_sound uinv_ok (matR congInv) (fun k j hk hj => by
      show mem (matR congInv k j) (matI (ptMat 19 congInv) k j)
      have hk' : k < 19 := hk
      have hj' : j < 19 := hj
      have e : matI (ptMat 19 congInv) k j = I.pt (matZ congInv k j) := by
        simp only [matI, ptMat]
        rw [nth_tab _ _ _ _ hk', nth_tab _ _ _ _ hj']
      rw [e]
      exact mem_pt _) i.val i.isLt
  rw [K_val] at h
  have e := fin_row_sum (matR cong) (matR congInv) i
  simp only [Matrix.mul_apply, Um, Vm]
  rw [e]
  exact h

theorem k_facts : 2 * kR * FR ≤ mu ∧ 0 < kR := by
  have hS := S_real_pos
  have hS0 := hS.ne'
  have h := k_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 2 * (kFix : ℝ) * (Ffix : ℝ) ≤ (mFix : ℝ) * (S : ℝ) := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < (kFix : ℝ) := by exact_mod_cast h.2
  constructor
  · have e1 : 2 * kR * FR = (2 * (kFix : ℝ) * (Ffix : ℝ)) / ((S : ℝ) * (S : ℝ)) := by
      simp only [kR, FR]
      field_simp
    have e2 : mu = ((mFix : ℝ) * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) := by
      simp only [mu]
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h1 (mul_pos hS hS).le
  · exact div_pos h2 hS

theorem hess_pos {z : Parameters} (hz : z ∈ cube rB) (u : Fin 19 → ℝ) :
    2 * kR * ∑ i : Fin 19, (u i) ^ 2
      ≤ ∑ i : Fin 19, (∑ j : Fin 19, E.h (ext z) i j * u j) * u i := by
  obtain ⟨w, hw⟩ := surj_left_factor Um Vm uinv_inj u
  have hu : ∀ a, a < 19 →
      ext u a = ∑ i ∈ Finset.range 19, matR cong a i * ext w i := by
    intro a ha
    have h0 := congrFun hw ⟨a, ha⟩
    rw [show ext u a = u ⟨a, ha⟩ from ext_apply u ⟨a, ha⟩, ← h0, sum_range_ext]
    simp [Matrix.mulVec, dotProduct, Um]
  have eU : ∑ i : Fin 19, (u i) ^ 2 = ∑ a ∈ Finset.range 19, (ext u a) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (ext u a) ^ 2) 19]
    exact Finset.sum_congr rfl (fun i _ => by rw [ext_apply])
  have eQ : ∑ i : Fin 19, (∑ j : Fin 19, E.h (ext z) i j * u j) * u i
      = ∑ a ∈ Finset.range 19, ∑ b ∈ Finset.range 19,
          E.h (ext z) a b * ext u a * ext u b := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun a => ∑ b ∈ Finset.range 19, E.h (ext z) a b * ext u a * ext u b) 19]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun b => E.h (ext z) i b * ext u i * ext u b) 19,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by rw [ext_apply, ext_apply]; ring)
  have eQ2 : ∑ a ∈ Finset.range 19, ∑ b ∈ Finset.range 19,
        E.h (ext z) a b * ext u a * ext u b
      = ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19, Mz z i j * ext w i * ext w j := by
    have step1 : ∑ a ∈ Finset.range 19, ∑ b ∈ Finset.range 19,
          E.h (ext z) a b * ext u a * ext u b
        = ∑ a ∈ Finset.range 19, ∑ b ∈ Finset.range 19,
          E.h (ext z) a b * (∑ i ∈ Finset.range 19, matR cong a i * ext w i)
            * (∑ j ∈ Finset.range 19, matR cong b j * ext w j) := by
      refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
      rw [hu a (Finset.mem_range.mp ha), hu b (Finset.mem_range.mp hb)]
    rw [step1]
    exact quad_change 19 (E.h (ext z)) (fun a i => matR cong a i) (ext w)
  have hG := gershgorin 19 (Mz z) mu
    (fun i j => congR_symm 19 cong (E.h (ext z)) (E_symm z) i j)
    (fun i hi => Mz_dom hz i hi) (ext w)
  have hN : ∑ a ∈ Finset.range 19, (ext u a) ^ 2
      ≤ FR * ∑ i ∈ Finset.range 19, (ext w i) ^ 2 := by
    have h1 := norm_change 19 (fun a i => matR cong a i) (ext w)
    have h2 : ∑ a ∈ Finset.range 19, ∑ i ∈ Finset.range 19, (matR cong a i) ^ 2 ≤ FR :=
      frob_sound frob_ok
    have h3 : ∑ a ∈ Finset.range 19, (ext u a) ^ 2
        = ∑ a ∈ Finset.range 19, (∑ i ∈ Finset.range 19, matR cong a i * ext w i) ^ 2 :=
      Finset.sum_congr rfl (fun a ha => by rw [hu a (Finset.mem_range.mp ha)])
    rw [h3]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  obtain ⟨hk1, hk2⟩ := k_facts
  have hw0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range 19, (ext w i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [eU, eQ, eQ2]
  calc 2 * kR * ∑ a ∈ Finset.range 19, (ext u a) ^ 2
      ≤ 2 * kR * (FR * ∑ i ∈ Finset.range 19, (ext w i) ^ 2) :=
        mul_le_mul_of_nonneg_left hN (by linarith)
    _ = (2 * kR * FR) * ∑ i ∈ Finset.range 19, (ext w i) ^ 2 := by ring
    _ ≤ mu * ∑ i ∈ Finset.range 19, (ext w i) ^ 2 := mul_le_mul_of_nonneg_right hk1 hw0
    _ ≤ _ := hG

/-! ### The certificate -/

/-- The local certificate of the N=11 root, with no hypotheses. -/
theorem local_certificate_exists :
    ∃ C : LocalCertificate, C.R = 19 / 20000 ∧ C.k = (kFix : ℝ) / (S : ℝ)
      ∧ ∀ j, |C.zstar j - ThomsonN11ChartData.center j| ≤ 1 / 10 ^ 18 := by
  obtain ⟨zs, hzs, hg⟩ := root_exists
  have hzsB : zs ∈ cube rB := fun j => le_trans (hzs j) (by norm_num [rT, rB])
  refine ⟨{ zstar := zs
            mem := fun j => le_trans (hzs j) (by norm_num [rT, radius])
            critical := critical_of_grad hzs hg
            R := 19 / 20000
            R_le := by norm_num [radius]
            k := (kFix : ℝ) / (S : ℝ)
            k_pos := k_facts.2
            growth := ?_ }, rfl, rfl, fun j => hzs j⟩
  intro z hz
  rw [energy_eq, energy_eq]
  exact growth_of_hessian_lower E ThomsonN11ChartData.center rB kR
    (fun z hz => E_exact_broad hz) (fun z hz u => hess_pos hz u) zs z hzsB hz hg

end

end N11Root

#print axioms N11Root.root_exists
#print axioms N11Root.critical_of_grad
#print axioms N11Root.hess_pos
#print axioms N11Root.local_certificate_exists
