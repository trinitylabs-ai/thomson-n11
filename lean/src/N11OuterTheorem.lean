import Mathlib
import N11RootEnergy
import N11OuterKernelB1
import N11OuterKernelB2
import N11OuterKernelB3
import N11OuterKernelB4
import N11OuterKernelB5
import N11OuterKernelB6
import N11OuterKernelV1
import N11OuterKernelV2
import N11OuterKernelV3
import N11OuterKernelV4
import N11OuterKernelM
import IntervalJetShell

/-!
# N=11 root: energy growth on the chart cube of radius 47/20000

Codex leaf 450 proves, outside Lean, that the root is the unique minimum of the
chart energy on the cube of radius `47/20000` around the chart center.  This
file proves the energy statement in Lean with the same mechanism (variation of
`Uᵀ Hess U` bounded by third derivatives, weighted row sums with positive
weights), with one simplification: the integration runs along the segment from
the exact critical point `zs`, where the gradient vanishes, instead of from the
rational center.  Then no separate treatment of an inner core is needed.

For `z` in the cube and `u = z - zs = U w`, at the point `zs + s u`
(which lies in the cube of radius `r_s = rT + s (rO - rT)`):

  `uᵀ Hess u = wᵀ (Uᵀ Hess U) w ≥ (m0 - r_s L) |w|²`,

so `E(z) - E(zs) ≥ ((m0 - rT L)/2 - (rO - rT) L/6) |w|² ≥ kO |z - zs|²`.

All numerical input is checked by the Lean kernel (`decide +kernel`) in
`N11OuterKernel*.lean`.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet ThomsonN11ChartData ThomsonN11Stationarity

noncomputable section

/-- Radius of the outer cube (Codex leaf 450). -/
def rO : ℝ := 47 / 20000
/-- Lower bound for the row margins of `Uᵀ Hess U` at the center. -/
def m0 : ℝ := (m0Fix : ℝ) / (S : ℝ)
/-- Bound for the weighted row sums of the symmetrized variation. -/
def Lr : ℝ := (Lfix : ℝ) / (S : ℝ)
/-- Quadratic growth coefficient on the outer cube. -/
def kO : ℝ := (kOfix : ℝ) / (S : ℝ)
/-- Bound for `|(Uᵀ (∂_k Hess) U)_ij|` on the outer cube. -/
def Wo (k i j : ℕ) : ℝ := (matZ (nth [] varOuterLits k) i j : ℝ) / (S : ℝ)
/-- The weights. -/
def aW (i : ℕ) : ℝ := ((nth 0 wFix i : ℤ) : ℝ)
/-- Symmetrized variation bound per unit radius. -/
def Csym (i j : ℕ) : ℝ := (symVar 19 varOuterLits i j : ℝ) / (S : ℝ)

theorem rO_le : rO * (S : ℝ) ≤ (rOuter : ℝ) := by norm_num [rO, S, rOuter]

/-! ### What the kernel checks say on the outer cube -/

theorem outerOK {z : Parameters} (hz : z ∈ cube rO) :
    TermsOK 19 rho (ext z) true terms jetsOuterLit := by
  have hb := box_mem z rOuter rO rO_le hz
  rw [terms_split]
  unfold jetsOuterLit
  exact (((((checkTerms_sound rho_table hb _ _ vars1 outer_ok_1).append
    (checkTerms_sound rho_table hb _ _ vars2 outer_ok_2)).append
    (checkTerms_sound rho_table hb _ _ vars3 outer_ok_3)).append
    (checkTerms_sound rho_table hb _ _ vars4 outer_ok_4)).append
    (checkTerms_sound rho_table hb _ _ vars5 outer_ok_5)).append
    (checkTerms_sound rho_table hb _ _ vars6 outer_ok_6)

theorem E_exact_outer {z : Parameters} (hz : z ∈ cube rO) : E.Exact 19 (ext z) :=
  total_exact (outerOK hz)

theorem ovar_ok_all : ∀ k, k < 19 →
    checkVar N cong (sliceOf N k terms jetsOuterLit) (nth [] varOuterLits k) = true := by
  intro k hk
  interval_cases k
  · exact ovar_ok_0
  · exact ovar_ok_1
  · exact ovar_ok_2
  · exact ovar_ok_3
  · exact ovar_ok_4
  · exact ovar_ok_5
  · exact ovar_ok_6
  · exact ovar_ok_7
  · exact ovar_ok_8
  · exact ovar_ok_9
  · exact ovar_ok_10
  · exact ovar_ok_11
  · exact ovar_ok_12
  · exact ovar_ok_13
  · exact ovar_ok_14
  · exact ovar_ok_15
  · exact ovar_ok_16
  · exact ovar_ok_17
  · exact ovar_ok_18

theorem varSumO_cast (i j : ℕ) :
    (varSum 19 varOuterLits i j : ℝ) / (S : ℝ) = ∑ k ∈ Finset.range 19, Wo k i j := by
  unfold varSum Wo
  rw [sumRangeInt_cast, Finset.sum_div]

theorem Mz_symm (z : Parameters) (i j : ℕ) : Mz z i j = Mz z j i :=
  congR_symm 19 cong (E.h (ext z)) (E_symm z) i j

/-- Variation of `Uᵀ Hess U` on a cube of radius `r ≤ rO` around the center. -/
theorem Mz_variation_outer {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ rO) {z : Parameters}
    (hz : z ∈ cube r) {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    |Mz z i j - Mz ThomsonN11ChartData.center i j|
      ≤ r * ((varSum 19 varOuterLits i j : ℝ) / (S : ℝ)) := by
  have hsub : ∀ z' : Parameters, z' ∈ cube r → z' ∈ cube rO :=
    fun z' hz' j => le_trans (hz' j) hr
  rw [varSumO_cast]
  exact cong_variation E cong ThomsonN11ChartData.center r Wo
    (fun z hz => E_exact_outer (hsub z hz))
    (fun z hz k hk a b ha hb =>
      var_sound (ovar_ok_all k hk) (fun a b => E.t (ext z) a b k)
        (fun a b ha hb => third_mem (outerOK (hsub z hz)) k ha hb) ha hb)
    z hz (center_mem r hr0) i j hi hj

theorem Mz_variation_sym {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ rO) {z : Parameters}
    (hz : z ∈ cube r) {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    |Mz z i j - Mz ThomsonN11ChartData.center i j| ≤ r * Csym i j := by
  have h1 := Mz_variation_outer hr0 hr hz hi hj
  have h2 := Mz_variation_outer hr0 hr hz hj hi
  rw [Mz_symm z j i, Mz_symm ThomsonN11ChartData.center j i] at h2
  exact le_mul_symVar h1 h2

/-- Row margins of `Uᵀ Hess U` at the center. -/
theorem Mc_margin0 (i : ℕ) (hi : i < 19) :
    m0 + ∑ j ∈ Finset.range 19,
        (if j = i then (0 : ℝ) else |Mz ThomsonN11ChartData.center i j|)
      ≤ Mz ThomsonN11ChartData.center i i := by
  have h := margins_sound center_margin_ok (by norm_num) (Mz ThomsonN11ChartData.center)
    (fun i j hi hj => mem_congEntry (E.h (ext ThomsonN11ChartData.center))
      (fun a b ha hb => hess_mem centerOK ha hb) hi hj) i hi
  simp only [Int.cast_zero, zero_div, zero_mul, add_zero] at h
  exact h

theorem weights_facts (i : ℕ) (hi : i < 19) :
    0 < aW i ∧ ∑ j ∈ Finset.range 19, Csym i j * aW j ≤ Lr * aW i :=
  weighted_sound weights_ok i hi

/-- Lower bound for the quadratic form of `Uᵀ Hess U` on the cube of radius `r ≤ rO`. -/
theorem quad_lower_outer {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ rO) {z : Parameters}
    (hz : z ∈ cube r) (w : ℕ → ℝ) :
    (m0 - r * Lr) * ∑ i ∈ Finset.range 19, (w i) ^ 2
      ≤ ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19, Mz z i j * w i * w j := by
  have hc : m0 * ∑ i ∈ Finset.range 19, (w i) ^ 2
      ≤ ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19,
          Mz ThomsonN11ChartData.center i j * w i * w j :=
    gershgorin 19 (Mz ThomsonN11ChartData.center) m0
      (fun i j => Mz_symm ThomsonN11ChartData.center i j) (fun i hi => Mc_margin0 i hi) w
  have hd : -(r * Lr * ∑ i ∈ Finset.range 19, (w i) ^ 2)
      ≤ ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19,
          (Mz z i j - Mz ThomsonN11ChartData.center i j) * w i * w j :=
    weighted_gershgorin 19 (fun i j => Mz z i j - Mz ThomsonN11ChartData.center i j)
      (fun i j => r * Csym i j) aW (r * Lr)
      (fun i j => by
        show Mz z i j - Mz ThomsonN11ChartData.center i j
          = Mz z j i - Mz ThomsonN11ChartData.center j i
        rw [Mz_symm z i j, Mz_symm ThomsonN11ChartData.center i j])
      (fun i hi => (weights_facts i hi).1)
      (fun i j hi hj => Mz_variation_sym hr0 hr hz hi hj)
      (fun i hi => by
        have h := mul_le_mul_of_nonneg_left (weights_facts i hi).2 hr0
        rw [Finset.mul_sum] at h
        have e : ∑ j ∈ Finset.range 19, r * Csym i j * aW j
            = ∑ j ∈ Finset.range 19, r * (Csym i j * aW j) :=
          Finset.sum_congr rfl (fun j _ => by ring)
        have e2 : r * Lr * aW i = r * (Lr * aW i) := by ring
        show ∑ j ∈ Finset.range 19, r * Csym i j * aW j ≤ r * Lr * aW i
        rw [e, e2]
        exact h) w
  have hsplit : ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19, Mz z i j * w i * w j
      = (∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19,
            Mz ThomsonN11ChartData.center i j * w i * w j)
        + ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19,
            (Mz z i j - Mz ThomsonN11ChartData.center i j) * w i * w j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit]
  have e3 : (m0 - r * Lr) * ∑ i ∈ Finset.range 19, (w i) ^ 2
      = m0 * ∑ i ∈ Finset.range 19, (w i) ^ 2
        - r * Lr * ∑ i ∈ Finset.range 19, (w i) ^ 2 := by ring
  rw [e3]
  linarith

/-! ### Change of variables `u = U w` -/

theorem cong_coords (u w : Fin 19 → ℝ) (hw : Um.mulVec w = u) (a : ℕ) (ha : a < 19) :
    ext u a = ∑ i ∈ Finset.range 19, matR cong a i * ext w i := by
  have h0 := congrFun hw ⟨a, ha⟩
  rw [show ext u a = u ⟨a, ha⟩ from ext_apply u ⟨a, ha⟩, ← h0, sum_range_ext]
  simp [Matrix.mulVec, dotProduct, Um]

theorem quad_as_cong (z : Parameters) (u w : Fin 19 → ℝ) (hw : Um.mulVec w = u) :
    ∑ i : Fin 19, (∑ j : Fin 19, E.h (ext z) i j * u j) * u i
      = ∑ i ∈ Finset.range 19, ∑ j ∈ Finset.range 19, Mz z i j * ext w i * ext w j := by
  have hu := cong_coords u w hw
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
  rw [eQ, eQ2]

theorem norm_as_cong (u w : Fin 19 → ℝ) (hw : Um.mulVec w = u) :
    ∑ i : Fin 19, (u i) ^ 2 ≤ FR * ∑ i ∈ Finset.range 19, (ext w i) ^ 2 := by
  have hu := cong_coords u w hw
  have eU : ∑ i : Fin 19, (u i) ^ 2 = ∑ a ∈ Finset.range 19, (ext u a) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (ext u a) ^ 2) 19]
    exact Finset.sum_congr rfl (fun i _ => by rw [ext_apply])
  have h1 := norm_change 19 (fun a i => matR cong a i) (ext w)
  have h2 : ∑ a ∈ Finset.range 19, ∑ i ∈ Finset.range 19, (matR cong a i) ^ 2 ≤ FR :=
    frob_sound frob_ok
  have h3 : ∑ a ∈ Finset.range 19, (ext u a) ^ 2
      = ∑ a ∈ Finset.range 19, (∑ i ∈ Finset.range 19, matR cong a i * ext w i) ^ 2 :=
    Finset.sum_congr rfl (fun a ha => by rw [hu a (Finset.mem_range.mp ha)])
  rw [eU, h3]
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)))

/-! ### Growth on the outer cube -/

theorem kO_facts :
    kO * FR ≤ (m0 - rT * Lr) / 2 - (rO - rT) * Lr / 6 ∧ 0 < kO ∧ (3 / 1000 : ℝ) ≤ kO := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [kO, FR, m0, Lr, rO, rT, kOfix, Ffix, m0Fix, Lfix, S]

/-- **Energy growth on the cube of radius 47/20000.** -/
theorem outer_growth {zs : Parameters} (hzs : zs ∈ cube rT)
    (hg : ∀ i : Fin 19, E.g (ext zs) i = 0) {z : Parameters} (hz : z ∈ cube rO) :
    E.v (ext zs) + kO * ∑ i : Fin 19, (z i - zs i) ^ 2 ≤ E.v (ext z) := by
  obtain ⟨w, hw⟩ := surj_left_factor Um Vm uinv_inj (z - zs)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ i ∈ Finset.range 19, (ext w i) ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hd : (0 : ℝ) ≤ rO - rT := by norm_num [rO, rT]
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, zs + s • (z - zs) ∈ cube (rT + s * (rO - rT)) :=
    fun s hs => cube_segment_radius hz hzs hs.1 hs.2
  have hrad : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ rT + s * (rO - rT) ∧ rT + s * (rO - rT) ≤ rO := by
    intro s hs
    have h1 := mul_nonneg hs.1 hd
    have h2 := mul_le_mul_of_nonneg_right hs.2 hd
    have h3 := rT_nonneg
    constructor <;> linarith
  have hmain := growth_of_hessian_affine E zs z ((m0 - rT * Lr) * Q) ((rO - rT) * Lr * Q)
    (fun s hs => E_exact_outer (fun j => le_trans (hseg s hs j) (hrad s hs).2))
    (fun s hs => by
      rw [quad_as_cong _ (z - zs) w hw]
      have h := quad_lower_outer (hrad s hs).1 (hrad s hs).2 (hseg s hs) (ext w)
      rw [← hQ] at h
      have e : (m0 - rT * Lr) * Q - (rO - rT) * Lr * Q * s
          = (m0 - (rT + s * (rO - rT)) * Lr) * Q := by ring
      rw [e]
      exact h)
    hg
  have hN := norm_as_cong (z - zs) w hw
  rw [← hQ] at hN
  obtain ⟨hk1, hk2, -⟩ := kO_facts
  have e : ∑ i : Fin 19, (z i - zs i) ^ 2 = ∑ i : Fin 19, ((z - zs) i) ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [e]
  have h1 : kO * ∑ i : Fin 19, ((z - zs) i) ^ 2 ≤ kO * (FR * Q) :=
    mul_le_mul_of_nonneg_left hN hk2.le
  have h2 : kO * FR * Q ≤ ((m0 - rT * Lr) / 2 - (rO - rT) * Lr / 6) * Q :=
    mul_le_mul_of_nonneg_right hk1 hQ0
  have e3 : ((m0 - rT * Lr) / 2 - (rO - rT) * Lr / 6) * Q
      = (m0 - rT * Lr) * Q / 2 - (rO - rT) * Lr * Q / 6 := by ring
  have e4 : kO * (FR * Q) = kO * FR * Q := by ring
  rw [e3] at h2
  rw [e4] at h1
  linarith

/-- The local certificate of the root together with its energy enclosure and the
growth bound on the chart cube of radius `47/20000`. -/
theorem outer_certificate :
    ∃ C : LocalCertificate,
      (∀ j, |C.zstar j - ThomsonN11ChartData.center j| ≤ 1 / 10 ^ 18)
      ∧ (40596450508190605 : ℝ) / 10 ^ 15 ≤ Thomson.energy (configuration C.zstar)
      ∧ Thomson.energy (configuration C.zstar) ≤ (40596450508190606 : ℝ) / 10 ^ 15
      ∧ ∀ z : Parameters, (∀ j, |z j - ThomsonN11ChartData.center j| ≤ 47 / 20000) →
          Thomson.energy (configuration C.zstar)
              + 3 / 1000 * ∑ j : Fin 19, (z j - C.zstar j) ^ 2
            ≤ Thomson.energy (configuration z) := by
  obtain ⟨zs, hzs, hg⟩ := root_exists
  obtain ⟨h1, h2⟩ := energy_tiny hzs
  refine ⟨certOf zs hzs hg, fun j => hzs j, ?_, ?_, ?_⟩
  · refine le_trans ?_ h1
    norm_num [energyLo, S]
  · refine le_trans h2 ?_
    norm_num [energyHi, S]
  · intro z hz
    show Thomson.energy (configuration zs) + 3 / 1000 * ∑ j : Fin 19, (z j - zs j) ^ 2
      ≤ Thomson.energy (configuration z)
    rw [energy_eq, energy_eq]
    have h := outer_growth hzs hg (z := z) hz
    have hs : (0 : ℝ) ≤ ∑ j : Fin 19, (z j - zs j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hk := mul_le_mul_of_nonneg_right kO_facts.2.2 hs
    show E.v (ext zs) + 3 / 1000 * ∑ j : Fin 19, (z j - zs j) ^ 2 ≤ E.v (ext z)
    linarith

end

end N11Root

#print axioms N11Root.outerOK
#print axioms N11Root.quad_lower_outer
#print axioms N11Root.outer_growth
#print axioms N11Root.outer_certificate
