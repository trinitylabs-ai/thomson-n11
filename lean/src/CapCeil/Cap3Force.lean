import CapCeil.Cap3Bv

/-! # `(3, 8)` Marked-Cap SDP: Compact Block Builder & Tangential Stationarity Rows (`Cap3Force`)

100% pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axiom`):
1. `mkPB`: constructs a `PB` block directly from `(n, L, sp)` so data files store only integer Cholesky matrices `L`.
2. `oneOK3` / `one_dim3`: rational 1D cell-cover envelope for `Fr3 t = (2 - 2t)^{-3/2}` via `Thomson.Recip.coverOK_sound`.
3. `stationary_reindex` & `site_tang_zero`: single-site tangential force identity from `Thomson.Stationary`.
4. `forceB_nonneg`, `forceO_nonneg`, `balance_nonneg`, `dirichlet_nonneg`: soundness of all 28 pair-only
   stationarity rows (`24` `polar_by_group` + `4` `balance`/`dirichlet`) used in `ceilings w2..w0`.
-/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Recip Finset
set_option maxHeartbeats 800000

/-! ## 1. Compact `PB` constructor from `BSpec` + integer Cholesky factor `L` -/

def mkPB (mom : ℕ → K3 → Row) (W : List CS3) (n : ℕ) (L : List (List ℤ)) (sp : BSpec) : PB :=
  let gRows := (List.range n).map (fun j => (List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j)))
  let rawCols := gRows.flatMap (fun col => col.flatMap (fun r => r.map Prod.fst))
  let cols := (normG ltN 14 (rawCols.map (fun c => (c, (1 : ℚ))))).map Prod.fst
  let rows := gRows.map (fun col => col.map (fun r => r.map (fun e => (cols.idxOf e.1, e.2))))
  ⟨n, L, rows, cols⟩

/-! ## 2. 1D Rational Envelope for `Fr3 t = 1 / (√(2 - 2t))^3` -/

noncomputable def Fr3 (x : ℝ) : ℝ := 1 / (Real.sqrt (2 - 2 * x)) ^ 3

def errP3 (ch : List ℚ) (n : ℕ) (c r E σ : ℚ) : List ℚ :=
  padd (pscale E [0, 0, 0, 1])
    (pscale σ (padd [1] (pscale (-1) (pmul [0, 0, 0, 1] (pcomp (gP ch n) (ysP c r))))))

def oneOK3 (ch : List ℚ) (n : ℕ) (c r E slo shi : ℚ) (cp cm : List (ℚ × ℚ)) : Bool :=
  decide (0 < slo) && decide (0 < r) && decide (slo * slo ≤ 2 - 2 * (c + r)) &&
    decide (2 - 2 * (c - r) ≤ shi * shi) && decide (0 ≤ shi) &&
    coverOK (errP3 ch n c r E 1) slo shi cp && coverOK (errP3 ch n c r E (-1)) slo shi cm

theorem one_dim3 (ch : List ℚ) (n : ℕ) (c r E slo shi : ℚ) (cp cm : List (ℚ × ℚ))
    (hok : oneOK3 ch n c r E slo shi cp cm = true) (x : ℝ) (hx1 : (c : ℝ) - r ≤ x) (hx2 : x ≤ (c : ℝ) + r) :
    |Fr3 x - gS ch n ((x - c) / r)| ≤ E := by
  simp only [oneOK3, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hslo, hr⟩, hlo⟩, hhi⟩, hshi⟩, hcp⟩, hcm⟩ := hok
  have hslo' : (0 : ℝ) < slo := by exact_mod_cast hslo
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := hr'.ne'
  have hlo' : (slo : ℝ) * slo ≤ 2 - 2 * ((c : ℝ) + r) := by exact_mod_cast hlo
  have hhi' : 2 - 2 * ((c : ℝ) - r) ≤ (shi : ℝ) * shi := by exact_mod_cast hhi
  have hshi' : (0 : ℝ) ≤ shi := by exact_mod_cast hshi
  have hpos : 0 ≤ 2 - 2 * x := by nlinarith [mul_self_nonneg (slo : ℝ)]
  have hs2 : Real.sqrt (2 - 2 * x) * Real.sqrt (2 - 2 * x) = 2 - 2 * x := Real.mul_self_sqrt hpos
  have hs1 : (slo : ℝ) ≤ Real.sqrt (2 - 2 * x) := by
    rw [← Real.sqrt_mul_self hslo'.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hs3 : Real.sqrt (2 - 2 * x) ≤ shi := by
    rw [← Real.sqrt_mul_self hshi']; exact Real.sqrt_le_sqrt (by linarith)
  have hsp : 0 < Real.sqrt (2 - 2 * x) := lt_of_lt_of_le hslo' hs1
  have hsp3 : 0 < (Real.sqrt (2 - 2 * x)) ^ 3 := pow_pos hsp 3
  unfold Fr3
  generalize Real.sqrt (2 - 2 * x) = s at hs2 hs1 hs3 hsp hsp3 ⊢
  have hs3_ne : s ^ 3 ≠ 0 := hsp3.ne'
  have hx : x = 1 - s * s / 2 := by linarith
  have hy : pev (ysP c r) s = (x - c) / r := by
    simp only [ysP, pev]; push_cast; rw [hx]; field_simp; ring
  have hs3_pev : pev [0, 0, 0, 1] s = s ^ 3 := by simp [pev]; ring
  have key : ∀ σ : ℚ, pev (errP3 ch n c r E σ) s = E * s ^ 3 + σ * (1 - s ^ 3 * gS ch n ((x - c) / r)) := by
    intro σ
    simp only [errP3, pev_padd, pev_pscale, pev_pmul, pev_pcomp, hy, pev_gP, hs3_pev]
    simp only [pev]; push_cast; ring
  have h1 := coverOK_sound _ cp slo shi hcp s hs1 hs3
  have h2 := coverOK_sound _ cm slo shi hcm s hs1 hs3
  rw [key] at h1 h2
  push_cast at h1 h2
  have e : 1 / s ^ 3 - gS ch n ((x - c) / r) = (1 - s ^ 3 * gS ch n ((x - c) / r)) / s ^ 3 := by
    field_simp
  rw [e, abs_le, le_div_iff₀ hsp3, div_le_iff₀ hsp3]
  constructor <;> linarith

def tou3 (ch : List ℚ) (n : ℕ) : CS3 :=
  (List.range (n + 1)).map (fun k => ((0, 0, k), ch.getD k 0))

theorem ev3_tou3 (ch : List ℚ) (n : ℕ) (x y z : ℝ) :
    ev3 (tou3 ch n) x y z = gS ch n z := by
  unfold ev3 tou3 gS
  rw [List.map_map]
  apply sum_map_congr; intro k _
  simp only [Function.comp_apply, m3, cheb_zero]; ring

theorem sub_one_mul_Fr3 {t : ℝ} (ht : t < 1) :
    (1 - t) * Fr3 t = (1 / 2 : ℝ) * Fr t := by
  unfold Fr3 Fr
  have hpos : 0 < 2 - 2 * t := by linarith
  have hs : 0 < Real.sqrt (2 - 2 * t) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (2 - 2 * t) ^ 2 = 2 - 2 * t := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (2 - 2 * t) ≠ 0 := hs.ne'
  have h1t : 1 - t = Real.sqrt (2 - 2 * t) ^ 2 / 2 := by linarith
  rw [h1t]
  field_simp

theorem unit_dot_sq_le_one (y a : V3) (hy : dot3 y y = 1) (ha : dot3 a a = 1) :
    dot3 y a ^ 2 ≤ 1 := by
  have hsum : 0 ≤ (y 0 - dot3 y a * a 0) ^ 2 + (y 1 - dot3 y a * a 1) ^ 2 + (y 2 - dot3 y a * a 2) ^ 2 := by
    positivity
  have hid : (y 0 - dot3 y a * a 0) ^ 2 + (y 1 - dot3 y a * a 1) ^ 2 + (y 2 - dot3 y a * a 2) ^ 2 =
      1 - dot3 y a ^ 2 := by
    simp only [dot3, Fin.sum_univ_three] at hy ha ⊢
    linear_combination hy + (y 0 * a 0 + y 1 * a 1 + y 2 * a 2) ^ 2 * ha
  linarith

theorem unit_dot_abs_le_one (y a : V3) (hy : dot3 y y = 1) (ha : dot3 a a = 1) :
    |dot3 y a| ≤ 1 := by
  have h := unit_dot_sq_le_one y a hy ha
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (dot3 y a + 1)], by nlinarith [sq_nonneg (dot3 y a - 1)]⟩

theorem proj_abs_le_one (y a b : V3) (hy : dot3 y y = 1) (ha : dot3 a a = 1) (hb : dot3 b b = 1) :
    |dot3 y b - dot3 y a * dot3 a b| ≤ 1 := by
  have hdet := Thomson.Cap55.gram_det_nonneg y a b hy ha hb
  have hu := unit_dot_sq_le_one y a hy ha
  have ht := unit_dot_sq_le_one a b ha hb
  set u := dot3 y a
  set v := dot3 y b
  set t := dot3 a b
  have hsq : (v - u * t) ^ 2 ≤ 1 := by
    have h1 : (v - u * t) ^ 2 ≤ (1 - u ^ 2) * (1 - t ^ 2) := by linarith only [hdet]
    have h2 : (1 - u ^ 2) * (1 - t ^ 2) ≤ 1 := by nlinarith only [hu, ht, sq_nonneg u, sq_nonneg t]
    linarith only [h1, h2]
  exact abs_le.mpr ⟨by nlinarith only [hsq, sq_nonneg (v - u * t + 1)],
                    by nlinarith only [hsq, sq_nonneg (v - u * t - 1)]⟩

theorem avg_sub {α : Type*} (S : List α) (f g : α → ℝ) :
    avg S (fun s => f s - g s) = avg S f - avg S g := by
  unfold avg
  rw [← sub_div, ← Thomson.Recip.sum_map_sub']

theorem avg_nonneg {α : Type*} (S : List α) (f : α → ℝ) (hf : ∀ s ∈ S, 0 ≤ f s) :
    0 ≤ avg S f := by
  unfold avg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply List.sum_nonneg
  intro y hy
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  exact hf s hs

theorem abs_avg_le_const {α : Type*} (S : List α) (hne : S ≠ []) (f : α → ℝ) (B : ℝ)
    (hf : ∀ s ∈ S, |f s| ≤ B) : |avg S f| ≤ B := by
  have hlen : 0 < (S.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  unfold avg
  rw [abs_div, abs_of_pos hlen, div_le_iff₀ hlen]
  have hsum := Thomson.Recip.abs_sum_le f (fun _ => B) S hf
  simpa [List.sum_replicate, nsmul_eq_mul, mul_comm] using hsum

/-! ## 3. Permutation invariance of `Thomson.Stationary` and single-site tangential force -/

theorem stationary_reindex {n : ℕ} {p : Thomson.Configuration n} (e : Equiv.Perm (Fin n))
    (hst : Thomson.Stationary p) : Thomson.Stationary (p ∘ e) := by
  intro v hv
  let v' : Thomson.Configuration n := fun i => v (e.symm i)
  have hv' : ThomsonStationarity.TangentVelocities p v' := by
    intro i
    simpa [v', Function.comp_apply] using hv (e.symm i)
  have h0 := hst v' hv'
  have heq : ThomsonStationarity.forceFirstVariation (p ∘ e) v =
      ThomsonStationarity.forceFirstVariation p v' := by
    unfold ThomsonStationarity.forceFirstVariation ThomsonStationarity.force
    congr 1
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    simp only [v', Function.comp_apply, Equiv.apply_symm_apply]
    congr 1
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro j _
    simp only [Equiv.apply_symm_apply]
  rwa [heq]

theorem sqDist_eq_two_sub_dot3 {a b : V3} (ha : dot3 a a = 1) (hb : dot3 b b = 1) :
    Thomson.sqDistance a b = 2 - 2 * dot3 a b := by
  simp only [Thomson.sqDistance, dot3, Fin.sum_univ_three] at ha hb ⊢
  nlinarith

theorem site_tang_zero {n : ℕ} {q : Thomson.Configuration n}
    (hu : ∀ i, dot3 (q i) (q i) = 1) (hst : Thomson.Stationary q) (y : V3) (i0 : Fin n) :
    ∑ j : Fin n, (if j ≠ i0 then
      (dot3 y (q j) - dot3 y (q i0) * dot3 (q i0) (q j)) * Fr3 (dot3 (q i0) (q j)) else 0) = 0 := by
  let v : Thomson.Configuration n := fun i k => if i = i0 then y k - dot3 y (q i0) * q i0 k else 0
  have hv : ThomsonStationarity.TangentVelocities q v := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have h1 := hu i
      simp only [v, ↓reduceIte, dot3, Fin.sum_univ_three] at h1 ⊢
      linear_combination -(y 0 * q i 0 + y 1 * q i 1 + y 2 * q i 2) * h1
    · simp [v, hi]
  have hz := hst v hv
  unfold ThomsonStationarity.forceFirstVariation at hz
  have hz' : ∑ i : Fin n, ∑ k : Fin 3, ThomsonStationarity.force q i k * v i k = 0 := by linarith
  rw [Finset.sum_eq_single i0
    (fun i _ hi => Finset.sum_eq_zero (fun k _ => by simp [v, hi]))
    (fun h => absurd (Finset.mem_univ i0) h)] at hz'
  simp only [v, ↓reduceIte, ThomsonStationarity.force, Finset.sum_mul] at hz'
  rw [Finset.sum_comm] at hz'
  have hterm : ∀ j : Fin n,
      (∑ k : Fin 3, (q i0 k - q j k) * ((Real.sqrt (Thomson.sqDistance (q i0) (q j))) ^ 3)⁻¹ *
        (y k - dot3 y (q i0) * q i0 k)) =
      -(if j ≠ i0 then (dot3 y (q j) - dot3 y (q i0) * dot3 (q i0) (q j)) * Fr3 (dot3 (q i0) (q j)) else 0) := by
    intro j
    by_cases hj : j = i0
    · subst hj; simp
    · rw [if_pos hj, sqDist_eq_two_sub_dot3 (hu i0) (hu j)]
      unfold Fr3
      have hdot : ∑ k : Fin 3, (q i0 k - q j k) * (y k - dot3 y (q i0) * q i0 k) =
          -(dot3 y (q j) - dot3 y (q i0) * dot3 (q i0) (q j)) := by
        have h1 := hu i0
        simp only [dot3, Fin.sum_univ_three] at h1 ⊢
        linear_combination -(y 0 * q i0 0 + y 1 * q i0 1 + y 2 * q i0 2) * h1
      have hpull : ∑ k : Fin 3, (q i0 k - q j k) * ((Real.sqrt (2 - 2 * dot3 (q i0) (q j))) ^ 3)⁻¹ *
            (y k - dot3 y (q i0) * q i0 k) =
          (∑ k : Fin 3, (q i0 k - q j k) * (y k - dot3 y (q i0) * q i0 k)) *
            ((Real.sqrt (2 - 2 * dot3 (q i0) (q j))) ^ 3)⁻¹ := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hpull, hdot, one_div]; ring
  simp_rw [hterm, Finset.sum_neg_distrib] at hz'
  linarith

/-! ## 4. Group, Balance, and Dirichlet identities on `Cfg3` -/

theorem groupB_tang_zero (c : Cfg3) {sc : Scheme} {s : ℝ} (hy : Hyp3 sc c s)
    (hst : Thomson.Stationary (pts3 c)) (φ : ℝ → ℝ) :
    (2 / 10 : ℝ) * avg c.sBB (fun q => φ (dot3 c.y q.1) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) * Fr3 (dot3 q.1 q.2)) +
    (8 / 10 : ℝ) * avg c.sBO (fun q => φ (dot3 c.y q.1) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) * Fr3 (dot3 q.1 q.2)) = 0 := by
  have hsite : ∀ a : Fin 3,
      φ (dot3 c.y (c.b a)) *
        ((∑ a' : Fin 3, if a' ≠ a then (dot3 c.y (c.b a') - dot3 c.y (c.b a) * dot3 (c.b a) (c.b a')) * Fr3 (dot3 (c.b a) (c.b a')) else 0) +
         (∑ m : Fin 8, (dot3 c.y (c.o m) - dot3 c.y (c.b a) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m)))) = 0 := by
    intro a
    have hz := site_tang_zero (unit_pts3 c hy) hst c.y (Fin.castAdd 8 a)
    rw [sum11_38] at hz
    have hca : ∀ a' : Fin 3, (Fin.castAdd 8 a' ≠ Fin.castAdd 8 a) ↔ (a' ≠ a) :=
      fun a' => not_congr Fin.castAdd_inj
    have hno : ∀ m : Fin 8, Fin.natAdd 3 m ≠ Fin.castAdd 8 a := fun m h => by
      have := congrArg Fin.val h; simp [Fin.natAdd, Fin.castAdd] at this; omega
    simp only [pts3_b, pts3_o, hca] at hz
    simp_rw [if_pos (hno _)] at hz
    rw [hz, mul_zero]
  have hsum : ∑ a : Fin 3, φ (dot3 c.y (c.b a)) *
      ((∑ a' : Fin 3, if a' ≠ a then (dot3 c.y (c.b a') - dot3 c.y (c.b a) * dot3 (c.b a) (c.b a')) * Fr3 (dot3 (c.b a) (c.b a')) else 0) +
       (∑ m : Fin 8, (dot3 c.y (c.o m) - dot3 c.y (c.b a) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m)))) = 0 :=
    Finset.sum_eq_zero (fun a _ => hsite a)
  rw [Cfg3.avg_sBB, Cfg3.avg_sBO]
  have e1 : (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then
        φ (dot3 c.y (c.b a)) * (dot3 c.y (c.b a') - dot3 c.y (c.b a) * dot3 (c.b a) (c.b a')) * Fr3 (dot3 (c.b a) (c.b a')) else 0) =
      ∑ a : Fin 3, φ (dot3 c.y (c.b a)) *
        (∑ a' : Fin 3, if a' ≠ a then (dot3 c.y (c.b a') - dot3 c.y (c.b a) * dot3 (c.b a) (c.b a')) * Fr3 (dot3 (c.b a) (c.b a')) else 0) := by
    apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _; split_ifs <;> ring
  have e2 : (∑ a : Fin 3, ∑ m : Fin 8,
        φ (dot3 c.y (c.b a)) * (dot3 c.y (c.o m) - dot3 c.y (c.b a) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m))) =
      ∑ a : Fin 3, φ (dot3 c.y (c.b a)) *
        (∑ m : Fin 8, (dot3 c.y (c.o m) - dot3 c.y (c.b a) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m))) := by
    apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  rw [e1, e2]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  linarith

theorem groupO_tang_zero (c : Cfg3) {sc : Scheme} {s : ℝ} (hy : Hyp3 sc c s)
    (hst : Thomson.Stationary (pts3 c)) (φ : ℝ → ℝ) :
    (3 / 10 : ℝ) * avg c.sBO (fun q => φ (dot3 c.y q.2) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) * Fr3 (dot3 q.1 q.2)) +
    (7 / 10 : ℝ) * avg c.sOO (fun q => φ (dot3 c.y q.1) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) * Fr3 (dot3 q.1 q.2)) = 0 := by
  have hsite : ∀ m : Fin 8,
      φ (dot3 c.y (c.o m)) *
        ((∑ a : Fin 3, (dot3 c.y (c.b a) - dot3 c.y (c.o m) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m))) +
         (∑ m' : Fin 8, if m' ≠ m then (dot3 c.y (c.o m') - dot3 c.y (c.o m) * dot3 (c.o m) (c.o m')) * Fr3 (dot3 (c.o m) (c.o m')) else 0)) = 0 := by
    intro m
    have hz := site_tang_zero (unit_pts3 c hy) hst c.y (Fin.natAdd 3 m)
    rw [sum11_38] at hz
    have hna : ∀ m' : Fin 8, (Fin.natAdd 3 m' ≠ Fin.natAdd 3 m) ↔ (m' ≠ m) :=
      fun m' => not_congr (Fin.natAdd_inj 3)
    have hcn : ∀ a : Fin 3, Fin.castAdd 8 a ≠ Fin.natAdd 3 m := fun a h => by
      have := congrArg Fin.val h; simp [Fin.natAdd, Fin.castAdd] at this; omega
    simp only [pts3_b, pts3_o, hna] at hz
    simp_rw [if_pos (hcn _)] at hz
    have hcomm : ∀ a : Fin 3, dot3 (c.o m) (c.b a) = dot3 (c.b a) (c.o m) :=
      fun a => Thomson.StarInst7.dot3_comm _ _
    simp only [hcomm] at hz
    rw [hz, mul_zero]
  have hsum : ∑ m : Fin 8, φ (dot3 c.y (c.o m)) *
      ((∑ a : Fin 3, (dot3 c.y (c.b a) - dot3 c.y (c.o m) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m))) +
       (∑ m' : Fin 8, if m' ≠ m then (dot3 c.y (c.o m') - dot3 c.y (c.o m) * dot3 (c.o m) (c.o m')) * Fr3 (dot3 (c.o m) (c.o m')) else 0)) = 0 :=
    Finset.sum_eq_zero (fun m _ => hsite m)
  rw [Cfg3.avg_sBO, Cfg3.avg_sOO]
  have e1 : (∑ a : Fin 3, ∑ m : Fin 8,
        φ (dot3 c.y (c.o m)) * (dot3 c.y (c.b a) - dot3 c.y (c.o m) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m))) =
      ∑ m : Fin 8, φ (dot3 c.y (c.o m)) *
        (∑ a : Fin 3, (dot3 c.y (c.b a) - dot3 c.y (c.o m) * dot3 (c.b a) (c.o m)) * Fr3 (dot3 (c.b a) (c.o m))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
  have e2 : (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then
        φ (dot3 c.y (c.o m)) * (dot3 c.y (c.o m') - dot3 c.y (c.o m) * dot3 (c.o m) (c.o m')) * Fr3 (dot3 (c.o m) (c.o m')) else 0) =
      ∑ m : Fin 8, φ (dot3 c.y (c.o m)) *
        (∑ m' : Fin 8, if m' ≠ m then (dot3 c.y (c.o m') - dot3 c.y (c.o m) * dot3 (c.o m) (c.o m')) * Fr3 (dot3 (c.o m) (c.o m')) else 0) := by
    apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m' _; split_ifs <;> ring
  rw [e1, e2]
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  linarith

theorem good_pts3 (c : Cfg3) (hg : Good3 c) (i j : Fin 11) (hne : j ≠ i) :
    dot3 (pts3 c i) (pts3 c j) < 1 := by
  obtain ⟨h1, -⟩ := hg
  -- decompose i, j ∈ Fin 3 ⊕ Fin 8
  have hi_cases : (∃ a : Fin 3, i = Fin.castAdd 8 a) ∨ (∃ m : Fin 8, i = Fin.natAdd 3 m) := by
    by_cases h : i.val < 3
    · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨i.val - 3, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
  have hj_cases : (∃ a : Fin 3, j = Fin.castAdd 8 a) ∨ (∃ m : Fin 8, j = Fin.natAdd 3 m) := by
    by_cases h : j.val < 3
    · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨j.val - 3, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
  rcases hi_cases with ⟨a, rfl⟩ | ⟨m, rfl⟩ <;> rcases hj_cases with ⟨a', rfl⟩ | ⟨m', rfl⟩
  · simp only [pts3_b]
    have ha' : a' ≠ a := fun h => hne (by subst h; rfl)
    have hmem : (c.b a, c.b a') ∈ c.samp 2 := by
      show (c.b a, c.b a') ∈ c.sBB
      simp only [Cfg3.sBB, List.mem_map]
      refine ⟨(a, a'), ?_, rfl⟩
      simp only [pairsNe, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨a, List.mem_finRange a, a', ⟨List.mem_finRange a', ha'⟩, rfl⟩
    exact h1 2 (by norm_num) _ hmem
  · simp only [pts3_b, pts3_o]
    have hmem : (c.b a, c.o m') ∈ c.samp 3 := by
      show (c.b a, c.o m') ∈ c.sBO
      simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map]
      exact ⟨a, List.mem_finRange a, m', List.mem_finRange m', rfl⟩
    exact h1 3 (by norm_num) _ hmem
  · simp only [pts3_o, pts3_b, Thomson.StarInst7.dot3_comm (c.o m) (c.b a')]
    have hmem : (c.b a', c.o m) ∈ c.samp 3 := by
      show (c.b a', c.o m) ∈ c.sBO
      simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map]
      exact ⟨a', List.mem_finRange a', m, List.mem_finRange m, rfl⟩
    exact h1 3 (by norm_num) _ hmem
  · simp only [pts3_o]
    have hm' : m' ≠ m := fun h => hne (by subst h; rfl)
    have hmem : (c.o m, c.o m') ∈ c.samp 4 := by
      show (c.o m, c.o m') ∈ c.sOO
      simp only [Cfg3.sOO, List.mem_map]
      refine ⟨(m, m'), ?_, rfl⟩
      simp only [pairsNe, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨m, List.mem_finRange m, m', ⟨List.mem_finRange m', hm'⟩, rfl⟩
    exact h1 4 (by norm_num) _ hmem

theorem sum11_sym_pair (c : Cfg3) (F : V3 → V3 → ℝ) (hF : ∀ u v, F u v = F v u) :
    (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then F (pts3 c i) (pts3 c j) else 0) =
      6 * avg c.sBB (fun q => F q.1 q.2) +
      48 * avg c.sBO (fun q => F q.1 q.2) +
      56 * avg c.sOO (fun q => F q.1 q.2) := by
  rw [sum11_38, Finset.sum_congr rfl (fun a _ => sum11_38 _), Finset.sum_congr rfl (fun m _ => sum11_38 _)]
  have hca : ∀ a1 a2 : Fin 3, (Fin.castAdd 8 a1 ≠ Fin.castAdd 8 a2) ↔ (a1 ≠ a2) :=
    fun a1 a2 => not_congr Fin.castAdd_inj
  have hna : ∀ m1 m2 : Fin 8, (Fin.natAdd 3 m1 ≠ Fin.natAdd 3 m2) ↔ (m1 ≠ m2) :=
    fun m1 m2 => not_congr (Fin.natAdd_inj 3)
  have hno : ∀ (a : Fin 3) (m : Fin 8), Fin.natAdd 3 m ≠ Fin.castAdd 8 a := fun a m h => by
    have := congrArg Fin.val h; simp [Fin.natAdd, Fin.castAdd] at this; omega
  have hcn : ∀ (m : Fin 8) (a : Fin 3), Fin.castAdd 8 a ≠ Fin.natAdd 3 m := fun m a h => by
    have := congrArg Fin.val h; simp [Fin.natAdd, Fin.castAdd] at this; omega
  simp only [pts3_b, pts3_o, hca, hna, Finset.sum_add_distrib]
  simp_rw [if_pos (hno _ _), if_pos (hcn _ _)]
  have hob : (∑ m : Fin 8, ∑ a : Fin 3, F (c.o m) (c.b a)) = ∑ a : Fin 3, ∑ m : Fin 8, F (c.b a) (c.o m) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro m _; exact hF _ _
  rw [hob, Cfg3.avg_sBB, Cfg3.avg_sBO, Cfg3.avg_sOO]
  ring

theorem balance_tang_zero (c : Cfg3) {sc : Scheme} {s : ℝ} (hy : Hyp3 sc c s)
    (hst : Thomson.Stationary (pts3 c)) :
    (3 / 110 : ℝ) * avg c.sBB (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * Fr (dot3 q.1 q.2)) +
    (24 / 110 : ℝ) * avg c.sBO (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * Fr (dot3 q.1 q.2)) +
    (28 / 110 : ℝ) * avg c.sOO (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * Fr (dot3 q.1 q.2)) = 0 := by
  have h1 : ∑ i : Fin 11, ∑ j : Fin 11,
      (if j ≠ i then (dot3 c.y (pts3 c j) - dot3 c.y (pts3 c i) * dot3 (pts3 c i) (pts3 c j)) *
        Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => site_tang_zero (unit_pts3 c hy) hst c.y i)
  have h2 : ∑ i : Fin 11, ∑ j : Fin 11,
      (if j ≠ i then (dot3 c.y (pts3 c i) - dot3 c.y (pts3 c j) * dot3 (pts3 c i) (pts3 c j)) *
        Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0) = 0 := by
    rw [Finset.sum_comm]; refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
    by_cases hji : j ≠ i
    · rw [if_pos hji, if_pos hji.symm, Thomson.StarInst7.dot3_comm (pts3 c j) (pts3 c i)]
    · rw [if_neg hji, if_neg (fun h => hji h.symm)]
  have hsum : ∑ i : Fin 11, ∑ j : Fin 11,
      (if j ≠ i then (dot3 c.y (pts3 c i) + dot3 c.y (pts3 c j)) * Fr (dot3 (pts3 c i) (pts3 c j)) else 0) = 0 := by
    have hadd : (∑ i : Fin 11, ∑ j : Fin 11,
        (if j ≠ i then (dot3 c.y (pts3 c j) - dot3 c.y (pts3 c i) * dot3 (pts3 c i) (pts3 c j)) *
          Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0)) +
      (∑ i : Fin 11, ∑ j : Fin 11,
        (if j ≠ i then (dot3 c.y (pts3 c i) - dot3 c.y (pts3 c j) * dot3 (pts3 c i) (pts3 c j)) *
          Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0)) =
      (1 / 2 : ℝ) * ∑ i : Fin 11, ∑ j : Fin 11,
        (if j ≠ i then (dot3 c.y (pts3 c i) + dot3 c.y (pts3 c j)) * Fr (dot3 (pts3 c i) (pts3 c j)) else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      by_cases hji : j ≠ i
      · simp only [if_pos hji]
        have hlt := good_pts3 c hy.good i j hji
        have hfr := sub_one_mul_Fr3 hlt
        linear_combination (dot3 c.y (pts3 c i) + dot3 c.y (pts3 c j)) * hfr
      · simp [hji]
    linarith
  rw [sum11_sym_pair c (fun u v => (dot3 c.y u + dot3 c.y v) * Fr (dot3 u v))
        (fun u v => by dsimp only; rw [Thomson.StarInst7.dot3_comm u v]; ring)] at hsum
  linarith

theorem dirichlet_tang_zero (c : Cfg3) {sc : Scheme} {s : ℝ} (hy : Hyp3 sc c s)
    (hst : Thomson.Stationary (pts3 c)) :
    (3 / 55 : ℝ) * avg c.sBB (fun q => (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * Fr3 (dot3 q.1 q.2) -
        ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * Fr (dot3 q.1 q.2)) +
    (24 / 55 : ℝ) * avg c.sBO (fun q => (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * Fr3 (dot3 q.1 q.2) -
        ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * Fr (dot3 q.1 q.2)) +
    (28 / 55 : ℝ) * avg c.sOO (fun q => (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * Fr3 (dot3 q.1 q.2) -
        ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * Fr (dot3 q.1 q.2)) = 0 := by
  have h1 : ∑ i : Fin 11, ∑ j : Fin 11,
      (if j ≠ i then dot3 c.y (pts3 c i) * (dot3 c.y (pts3 c j) - dot3 c.y (pts3 c i) * dot3 (pts3 c i) (pts3 c j)) *
        Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    have hz := site_tang_zero (unit_pts3 c hy) hst c.y i
    have : (∑ j : Fin 11, if j ≠ i then dot3 c.y (pts3 c i) *
        (dot3 c.y (pts3 c j) - dot3 c.y (pts3 c i) * dot3 (pts3 c i) (pts3 c j)) *
        Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0) =
      dot3 c.y (pts3 c i) * ∑ j : Fin 11, (if j ≠ i then
        (dot3 c.y (pts3 c j) - dot3 c.y (pts3 c i) * dot3 (pts3 c i) (pts3 c j)) *
        Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    rw [this, hz, mul_zero]
  have h2 : ∑ i : Fin 11, ∑ j : Fin 11,
      (if j ≠ i then dot3 c.y (pts3 c j) * (dot3 c.y (pts3 c i) - dot3 c.y (pts3 c j) * dot3 (pts3 c i) (pts3 c j)) *
        Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0) = 0 := by
    rw [Finset.sum_comm]; refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
    by_cases hji : j ≠ i
    · rw [if_pos hji, if_pos hji.symm, Thomson.StarInst7.dot3_comm (pts3 c j) (pts3 c i)]
    · rw [if_neg hji, if_neg (fun h => hji h.symm)]
  have hsum : ∑ i : Fin 11, ∑ j : Fin 11,
      (if j ≠ i then
        (dot3 c.y (pts3 c i) - dot3 c.y (pts3 c j)) ^ 2 * Fr3 (dot3 (pts3 c i) (pts3 c j)) -
        ((dot3 c.y (pts3 c i) ^ 2 + dot3 c.y (pts3 c j) ^ 2) / 2) * Fr (dot3 (pts3 c i) (pts3 c j)) else 0) = 0 := by
    have hadd : (∑ i : Fin 11, ∑ j : Fin 11,
        (if j ≠ i then dot3 c.y (pts3 c i) * (dot3 c.y (pts3 c j) - dot3 c.y (pts3 c i) * dot3 (pts3 c i) (pts3 c j)) *
          Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0)) +
      (∑ i : Fin 11, ∑ j : Fin 11,
        (if j ≠ i then dot3 c.y (pts3 c j) * (dot3 c.y (pts3 c i) - dot3 c.y (pts3 c j) * dot3 (pts3 c i) (pts3 c j)) *
          Fr3 (dot3 (pts3 c i) (pts3 c j)) else 0)) =
      -(∑ i : Fin 11, ∑ j : Fin 11,
        (if j ≠ i then
          (dot3 c.y (pts3 c i) - dot3 c.y (pts3 c j)) ^ 2 * Fr3 (dot3 (pts3 c i) (pts3 c j)) -
          ((dot3 c.y (pts3 c i) ^ 2 + dot3 c.y (pts3 c j) ^ 2) / 2) * Fr (dot3 (pts3 c i) (pts3 c j)) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases hji : j ≠ i
      · simp only [if_pos hji]
        have hlt := good_pts3 c hy.good i j hji
        have hfr := sub_one_mul_Fr3 hlt
        linear_combination (dot3 c.y (pts3 c i) ^ 2 + dot3 c.y (pts3 c j) ^ 2) * hfr
      · simp [hji]
    linarith
  rw [sum11_sym_pair c
        (fun u v => (dot3 c.y u - dot3 c.y v) ^ 2 * Fr3 (dot3 u v) -
          ((dot3 c.y u ^ 2 + dot3 c.y v ^ 2) / 2) * Fr (dot3 u v))
        (fun u v => by dsimp only; rw [Thomson.StarInst7.dot3_comm u v]; ring)] at hsum
  linarith

/-! ## 5. Certificate Row Soundness Theorems for `cert.nn` -/

theorem inR2_bounds (sc : Scheme) {t : ℝ} (hr : (0 : ℚ) < (sc.cst 2).2.1) (ht : |nx sc 2 t| ≤ 1) :
    ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t ∧ t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 := by
  have hr' : (0 : ℝ) < (sc.cst 2).2.1 := by exact_mod_cast hr
  unfold nx at ht
  rw [abs_div, abs_of_pos hr', div_le_one hr', abs_le] at ht
  constructor <;> linarith

/-- `polar_by_group` row for `group = B`, test degree `deg`, sign `σ ∈ {1, -1}`. -/
theorem forceB_nonneg (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (ch : List ℚ) (n deg wo wfBB wfBO : ℕ) (err σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr3 t - gS ch n (nx sc 2 t)| ≤ err)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (2 / 10), 2, (deg, 0, 0), (0, 0, 0), wfBB⟩,
       ⟨σ * (8 / 10), 3, (deg, 0, 0), (0, 0, 0), wfBO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (2 / 10), 2, (deg, 0, 0), (0, 0, 0), wfBB⟩,
       ⟨σ * (8 / 10), 3, (deg, 0, 0), (0, 0, 0), wfBO⟩] = true)
    (hWo : W.getD wo [] = one3)
    (hWfBB : W.getD wfBB [] = mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch n))
    (hWfBO : W.getD wfBO [] = mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch n)) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
    if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 0 = c.sB from rfl, show c.samp 2 = c.sBB from rfl, show c.samp 3 = c.sBO from rfl,
    crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), if_neg (show ¬ (2 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (3 : ℕ) < 2 by norm_num), show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
    show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    hWo, hWfBB, hWfBO, ev3_one, m3, cheb_zero, one_mul, mul_one]
  have hB1 : avg c.sB (fun _ => (1 : ℝ)) = 1 := Thomson.StarInst7.avg_const c.sB (c.samp_ne_nil 0) 1
  rw [hB1, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have herr0 : (0 : ℝ) ≤ err := by
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB 0 1 (by decide))
    exact (abs_nonneg _).trans (hfit _ ht1 ht2)
  have hBB : ∀ q ∈ c.sBB,
      |cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq
    have hc1 := cheb_abs_le _ (hy.hB a) deg
    have hp1 := proj_abs_le_one c.y (c.b a) (c.b a') hy.unitY (hy.unitB a) (hy.unitB a')
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB a a' hne)
    have hf1 := hfit (dot3 (c.b a) (c.b a')) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 0 (dot3 c.y (c.b a)))| * |dot3 c.y (c.b a') - dot3 c.y (c.b a) * dot3 (c.b a) (c.b a')| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hBO : ∀ q ∈ c.sBO,
      |cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨a, -, m, -, rfl⟩ := hq
    have hc1 := cheb_abs_le _ (hy.hB a) deg
    have hp1 := proj_abs_le_one c.y (c.b a) (c.o m) hy.unitY (hy.unitB a) (hy.unitO m)
    have hbo_nx : |nx sc 2 (dot3 (c.b a) (c.o m))| ≤ 1 := by rw [← nx3]; exact hy.hBO a m
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hbo_nx
    have hf1 := hfit (dot3 (c.b a) (c.o m)) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 0 (dot3 c.y (c.b a)))| * |dot3 c.y (c.o m) - dot3 c.y (c.b a) * dot3 (c.b a) (c.o m)| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hevBB : avg c.sBB (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch n))
        (nx sc 0 (dot3 c.y q.1)) (nx sc 0 (dot3 c.y q.2)) (nx sc 2 (dot3 q.1 q.2)) *
        cheb deg (nx sc 0 (dot3 c.y q.1))) =
      avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht]
    push_cast; ring
  have hevBO : avg c.sBO (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch n))
        (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2)) *
        cheb deg (nx sc 0 (dot3 c.y q.1))) =
      avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht, nx3]
    push_cast; ring
  rw [hevBB, hevBO]
  have hz := groupB_tang_zero c hy hst (fun u => cheb deg (nx sc 0 u))
  have hbBB := abs_avg_le_const c.sBB (c.samp_ne_nil 2) _ err hBB
  have hbBO := abs_avg_le_const c.sBO (c.samp_ne_nil 3) _ err hBO
  have hdiffBB : avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sBB (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  have hdiffBO : avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sBO (fun q => cheb deg (nx sc 0 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  rw [hdiffBB] at hbBB; rw [hdiffBO] at hbBO
  obtain ⟨hbBB1, hbBB2⟩ := abs_le.mp hbBB
  obtain ⟨hbBO1, hbBO2⟩ := abs_le.mp hbBO
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

/-- `polar_by_group` row for `group = O`, test degree `deg`, sign `σ ∈ {1, -1}`. -/
theorem forceO_nonneg (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (ch : List ℚ) (n deg wo wfOB wfOO : ℕ) (err σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr3 t - gS ch n (nx sc 2 t)| ≤ err)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 10), 3, (0, deg, 0), (0, 0, 0), wfOB⟩,
       ⟨σ * (7 / 10), 4, (deg, 0, 0), (0, 0, 0), wfOO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨err, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 10), 3, (0, deg, 0), (0, 0, 0), wfOB⟩,
       ⟨σ * (7 / 10), 4, (deg, 0, 0), (0, 0, 0), wfOO⟩] = true)
    (hWo : W.getD wo [] = one3)
    (hWfOB : W.getD wfOB [] = mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch n))
    (hWfOO : W.getD wfOO [] = mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch n)) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 0 = c.sB from rfl, show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
    crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (4 : ℕ) < 2 by norm_num), show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
    hWo, hWfOB, hWfOO, ev3_one, m3, cheb_zero, one_mul, mul_one]
  have hB1 : avg c.sB (fun _ => (1 : ℝ)) = 1 := Thomson.StarInst7.avg_const c.sB (c.samp_ne_nil 0) 1
  rw [hB1, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  have herr0 : (0 : ℝ) ≤ err := by
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB 0 1 (by decide))
    exact (abs_nonneg _).trans (hfit _ ht1 ht2)
  have hOB : ∀ q ∈ c.sBO,
      |cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨a, -, m, -, rfl⟩ := hq
    have hc1 := cheb_abs_le _ (hy.hO m) deg
    have hp1 := proj_abs_le_one c.y (c.o m) (c.b a) hy.unitY (hy.unitO m) (hy.unitB a)
    rw [Thomson.StarInst7.dot3_comm (c.o m) (c.b a)] at hp1
    have hbo_nx : |nx sc 2 (dot3 (c.b a) (c.o m))| ≤ 1 := by rw [← nx3]; exact hy.hBO a m
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hbo_nx
    have hf1 := hfit (dot3 (c.b a) (c.o m)) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 1 (dot3 c.y (c.o m)))| * |dot3 c.y (c.b a) - dot3 c.y (c.o m) * dot3 (c.b a) (c.o m)| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hOO : ∀ q ∈ c.sOO,
      |cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))| ≤ err := by
    intro q hq
    simp only [Cfg3.sOO, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hne := mem_pairsNe hp
    have hc1 := cheb_abs_le _ (hy.hO p.1) deg
    have hp1 := proj_abs_le_one c.y (c.o p.1) (c.o p.2) hy.unitY (hy.unitO p.1) (hy.unitO p.2)
    have hoo_nx : |nx sc 2 (dot3 (c.o p.1) (c.o p.2))| ≤ 1 := by rw [← nx4]; exact hy.hOO p.1 p.2 hne
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hoo_nx
    have hf1 := hfit (dot3 (c.o p.1) (c.o p.2)) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul, abs_mul]
    have h12 : |cheb deg (nx sc 1 (dot3 c.y (c.o p.1)))| * |dot3 c.y (c.o p.2) - dot3 c.y (c.o p.1) * dot3 (c.o p.1) (c.o p.2)| ≤ 1 := by
      have := mul_le_mul hc1 hp1 (abs_nonneg _) zero_le_one; linarith
    calc _ ≤ 1 * (err : ℝ) := mul_le_mul h12 hf1 (abs_nonneg _) zero_le_one
      _ = err := one_mul _
  have hevOB : avg c.sBO (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch n))
        (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2)) *
        cheb deg (nx sc 1 (dot3 c.y q.2))) =
      avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht, nx3]
    push_cast; ring
  have hevOO : avg c.sOO (fun q =>
      ev3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch n))
        (nx sc 1 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 4 (dot3 q.1 q.2)) *
        cheb deg (nx sc 1 (dot3 c.y q.1))) =
      avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, ht⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num)
      (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, ht, nx4]
    push_cast; ring
  rw [hevOB, hevOO]
  have hz := groupO_tang_zero c hy hst (fun v => cheb deg (nx sc 1 v))
  have hbOB := abs_avg_le_const c.sBO (c.samp_ne_nil 3) _ err hOB
  have hbOO := abs_avg_le_const c.sOO (c.samp_ne_nil 4) _ err hOO
  have hdiffOB : avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sBO (fun q => cheb deg (nx sc 1 (dot3 c.y q.2)) * (dot3 c.y q.1 - dot3 c.y q.2 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  have hdiffOO : avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        (gS ch n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2))) =
      avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        gS ch n (nx sc 2 (dot3 q.1 q.2))) -
      avg c.sOO (fun q => cheb deg (nx sc 1 (dot3 c.y q.1)) * (dot3 c.y q.2 - dot3 c.y q.1 * dot3 q.1 q.2) *
        Fr3 (dot3 q.1 q.2)) := by
    rw [← avg_sub]; apply avg_congr; intro q _; ring
  rw [hdiffOB] at hbOB; rw [hdiffOO] at hbOO
  obtain ⟨hbOB1, hbOB2⟩ := abs_le.mp hbOB
  obtain ⟨hbOO1, hbOO2⟩ := abs_le.mp hbOO
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

/-- `strong_minimizer_force` `balance` row (`σ ∈ {1, -1}`, rows 0 and 1). -/
theorem balance_nonneg (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (cf : List ℚ) (n wo wbBB wbBO wbOO : ℕ) (ef σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr t - gS cf n (nx sc 2 t)| ≤ ef)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨ef, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 110), 2, (0, 0, 0), (0, 0, 0), wbBB⟩,
       ⟨σ * (24 / 110), 3, (0, 0, 0), (0, 0, 0), wbBO⟩,
       ⟨σ * (28 / 110), 4, (0, 0, 0), (0, 0, 0), wbOO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨ef, 0, (0, 0, 0), (0, 0, 0), wo⟩,
       ⟨σ * (3 / 110), 2, (0, 0, 0), (0, 0, 0), wbBB⟩,
       ⟨σ * (24 / 110), 3, (0, 0, 0), (0, 0, 0), wbBO⟩,
       ⟨σ * (28 / 110), 4, (0, 0, 0), (0, 0, 0), wbOO⟩] = true)
    (hWo : W.getD wo [] = one3)
    (hWbBB : W.getD wbBB [] = mul3 (lin3 [(1, (uvt sc 0 0 2).u), (1, (uvt sc 0 0 2).v)]) (tou3 cf n))
    (hWbBO : W.getD wbBO [] = mul3 (lin3 [(1, (uvt sc 0 1 3).u), (1, (uvt sc 0 1 3).v)]) (tou3 cf n))
    (hWbOO : W.getD wbOO [] = mul3 (lin3 [(1, (uvt sc 1 1 4).u), (1, (uvt sc 1 1 4).v)]) (tou3 cf n)) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (0 : ℕ) < 10 by norm_num), if_pos (show (0 : ℕ) < 5 by norm_num),
    if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 0 = c.sB from rfl, show c.samp 2 = c.sBB from rfl,
    show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
    crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), if_neg (show ¬ (2 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (3 : ℕ) < 2 by norm_num), if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
    show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
    show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
    hWo, hWbBB, hWbBO, hWbOO, ev3_one, m3, cheb_zero, one_mul, mul_one]
  have hB1 : avg c.sB (fun _ => (1 : ℝ)) = 1 := Thomson.StarInst7.avg_const c.sB (c.samp_ne_nil 0) 1
  rw [hB1, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  have hef0 : (0 : ℝ) ≤ ef := by
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 (hy.hBB 0 1 (by decide))
    exact (abs_nonneg _).trans (hfit _ ht1 ht2)
  have hpt : ∀ (a b : V3), dot3 a a = 1 → dot3 b b = 1 → |nx sc 2 (dot3 a b)| ≤ 1 →
      |(dot3 c.y a + dot3 c.y b) * (gS cf n (nx sc 2 (dot3 a b)) - Fr (dot3 a b))| ≤ 2 * (ef : ℝ) := by
    intro a b ha hb hnx
    have hu := unit_dot_abs_le_one c.y a hy.unitY ha
    have hv := unit_dot_abs_le_one c.y b hy.unitY hb
    have huv : |dot3 c.y a + dot3 c.y b| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hnx
    have hf1 := hfit (dot3 a b) ht1 ht2
    rw [abs_sub_comm] at hf1
    rw [abs_mul]
    exact mul_le_mul huv hf1 (abs_nonneg _) (by norm_num)
  have hBB : ∀ q ∈ c.sBB, |(dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))| ≤ 2 * (ef : ℝ) := by
    intro q hq; obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq
    exact hpt _ _ (hy.unitB a) (hy.unitB a') (hy.hBB a a' hne)
  have hBO : ∀ q ∈ c.sBO, |(dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))| ≤ 2 * (ef : ℝ) := by
    intro q hq; simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq; obtain ⟨a, -, m, -, rfl⟩ := hq
    exact hpt _ _ (hy.unitB a) (hy.unitO m) (by rw [← nx3]; exact hy.hBO a m)
  have hOO : ∀ q ∈ c.sOO, |(dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))| ≤ 2 * (ef : ℝ) := by
    intro q hq; simp only [Cfg3.sOO, List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
    exact hpt _ _ (hy.unitO p.1) (hy.unitO p.2) (by rw [← nx4]; exact hy.hOO p.1 p.2 (mem_pairsNe hp))
  have hevBB : avg c.sBB (fun q => ev3 (mul3 (lin3 [(1, (uvt sc 0 0 2).u), (1, (uvt sc 0 0 2).v)]) (tou3 cf n))
      (nx sc 0 (dot3 c.y q.1)) (nx sc 0 (dot3 c.y q.2)) (nx sc 2 (dot3 q.1 q.2))) =
      avg c.sBB (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv]; push_cast; ring
  have hevBO : avg c.sBO (fun q => ev3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (1, (uvt sc 0 1 3).v)]) (tou3 cf n))
      (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2))) =
      avg c.sBO (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, nx3]; push_cast; ring
  have hevOO : avg c.sOO (fun q => ev3 (mul3 (lin3 [(1, (uvt sc 1 1 4).u), (1, (uvt sc 1 1 4).v)]) (tou3 cf n))
      (nx sc 1 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 4 (dot3 q.1 q.2))) =
      avg c.sOO (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) := by
    apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [ev3_mul, ev3_lin3, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hu, hv, nx4]; push_cast; ring
  rw [hevBB, hevBO, hevOO]
  have hz := balance_tang_zero c hy hst
  have hbBB := abs_avg_le_const c.sBB (c.samp_ne_nil 2) _ (2 * (ef : ℝ)) hBB
  have hbBO := abs_avg_le_const c.sBO (c.samp_ne_nil 3) _ (2 * (ef : ℝ)) hBO
  have hbOO := abs_avg_le_const c.sOO (c.samp_ne_nil 4) _ (2 * (ef : ℝ)) hOO
  have hdiff : ∀ (S : List (V3 × V3)),
      avg S (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * (gS cf n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2))) =
      avg S (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * gS cf n (nx sc 2 (dot3 q.1 q.2))) -
      avg S (fun q => (dot3 c.y q.1 + dot3 c.y q.2) * Fr (dot3 q.1 q.2)) := by
    intro S; rw [← avg_sub]; apply avg_congr; intro q _; ring
  rw [hdiff] at hbBB hbBO hbOO
  obtain ⟨_, _⟩ := abs_le.mp hbBB
  obtain ⟨_, _⟩ := abs_le.mp hbBO
  obtain ⟨_, _⟩ := abs_le.mp hbOO
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

def dirPoly (sc : Scheme) (ga gb gt n : ℕ) (g ff : List ℚ) (dg df σ : ℚ) : CS3 :=
  let U := uvt sc ga gb gt
  let w := lin3 [(1, U.u), (-1, U.v)]
  let w2 := mul3 w w
  let uv2 := lin3 [(1 / 2, mul3 U.u U.u), (1 / 2, mul3 U.v U.v)]
  lin3 [(dg, w2), (df, uv2), (σ, mul3 w2 (tou3 g n)), (-σ, mul3 uv2 (tou3 ff n))]

/-- `strong_minimizer_force` `dirichlet` row (`σ ∈ {1, -1}`, rows 2 and 3). -/
theorem dirichlet_nonneg (sc : Scheme) (h : SC3 sc) (hr2 : (0 : ℚ) < (sc.cst 2).2.1) (nt : ℕ) (c : Cfg3) {s : ℝ}
    (hy : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c))
    (W : List CS3) (g ff : List ℚ) (n wdBB wdBO wdOO : ℕ) (dg df σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (row : Row)
    (hfit3 : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr3 t - gS g n (nx sc 2 t)| ≤ dg)
    (hfit1 : ∀ t : ℝ, ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t → t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1 →
      |Fr t - gS ff n (nx sc 2 t)| ≤ df)
    (hrow : row = entryRow (mom3 sc nt) W
      [⟨3 / 55, 2, (0, 0, 0), (0, 0, 0), wdBB⟩,
       ⟨24 / 55, 3, (0, 0, 0), (0, 0, 0), wdBO⟩,
       ⟨28 / 55, 4, (0, 0, 0), (0, 0, 0), wdOO⟩])
    (hpOK : partsOK (supp3 sc nt) W
      [⟨3 / 55, 2, (0, 0, 0), (0, 0, 0), wdBB⟩,
       ⟨24 / 55, 3, (0, 0, 0), (0, 0, 0), wdBO⟩,
       ⟨28 / 55, 4, (0, 0, 0), (0, 0, 0), wdOO⟩] = true)
    (hWdBB : W.getD wdBB [] = dirPoly sc 0 0 2 n g ff dg df σ)
    (hWdBO : W.getD wdBO [] = dirPoly sc 0 1 3 n g ff dg df σ)
    (hWdOO : W.getD wdOO [] = dirPoly sc 1 1 4 n g ff dg df σ) :
    0 ≤ rval row (ext (yv3 sc nt c)) := by
  rw [hrow, rval_entryRow (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) _ (momsem3 sc h nt c hy.good) W _ hpOK]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal,
    Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
    if_pos (show (3 : ℕ) < 10 by norm_num), if_pos (show (3 : ℕ) < 5 by norm_num),
    if_pos (show (4 : ℕ) < 10 by norm_num), if_pos (show (4 : ℕ) < 5 by norm_num),
    avg_map, show c.samp 2 = c.sBB from rfl, show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
    crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num), if_neg (show ¬ (3 : ℕ) < 2 by norm_num),
    if_neg (show ¬ (4 : ℕ) < 2 by norm_num),
    show paL3.getD 2 0 = 0 from rfl, show pbL3.getD 2 0 = 0 from rfl,
    show paL3.getD 3 0 = 0 from rfl, show pbL3.getD 3 0 = 1 from rfl,
    show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl,
    hWdBB, hWdBO, hWdOO, m3, cheb_zero, one_mul, mul_one]
  have nx3 : ∀ t, nx sc 3 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst3]
  have nx4 : ∀ t, nx sc 4 t = nx sc 2 t := fun t => by unfold nx; rw [h.cst4]
  let E := fun q : V3 × V3 =>
    (dg : ℝ) * (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 +
    (df : ℝ) * ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) +
    (σ : ℝ) * ((dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * (gS g n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2)) -
      ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * (gS ff n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2)))
  let D := fun q : V3 × V3 =>
    (dot3 c.y q.1 - dot3 c.y q.2) ^ 2 * Fr3 (dot3 q.1 q.2) -
    ((dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2) * Fr (dot3 q.1 q.2)
  have hpt : ∀ (q : V3 × V3), |nx sc 2 (dot3 q.1 q.2)| ≤ 1 → 0 ≤ E q := by
    intro q hnx
    obtain ⟨ht1, ht2⟩ := inR2_bounds sc hr2 hnx
    obtain ⟨hg1, hg2⟩ := abs_le.mp (hfit3 (dot3 q.1 q.2) ht1 ht2)
    obtain ⟨hf1, hf2⟩ := abs_le.mp (hfit1 (dot3 q.1 q.2) ht1 ht2)
    set w2 : ℝ := (dot3 c.y q.1 - dot3 c.y q.2) ^ 2
    set uv2 : ℝ := (dot3 c.y q.1 ^ 2 + dot3 c.y q.2 ^ 2) / 2
    have hw2 : 0 ≤ w2 := sq_nonneg _
    have huv2 : 0 ≤ uv2 := by dsimp only [uv2]; positivity
    have mw1 := mul_le_mul_of_nonneg_left hg1 hw2
    have mw2 := mul_le_mul_of_nonneg_left hg2 hw2
    have mu1 := mul_le_mul_of_nonneg_left hf1 huv2
    have mu2 := mul_le_mul_of_nonneg_left hf2 huv2
    change 0 ≤ (dg : ℝ) * w2 + (df : ℝ) * uv2 +
      (σ : ℝ) * (w2 * (gS g n (nx sc 2 (dot3 q.1 q.2)) - Fr3 (dot3 q.1 q.2)) -
        uv2 * (gS ff n (nx sc 2 (dot3 q.1 q.2)) - Fr (dot3 q.1 q.2)))
    rcases hσ with rfl | rfl <;> push_cast
    · linarith only [mw1, mw2, mu1, mu2]
    · linarith only [mw1, mw2, mu1, mu2]
  have hevBB : avg c.sBB (fun q => ev3 (dirPoly sc 0 0 2 n g ff dg df σ)
      (nx sc 0 (dot3 c.y q.1)) (nx sc 0 (dot3 c.y q.2)) (nx sc 2 (dot3 q.1 q.2))) =
      avg c.sBB E + (σ : ℝ) * avg c.sBB D := by
    rw [← avg_mul, ← avg_add]; apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 0 2 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [dirPoly, ev3_lin3, ev3_mul, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E, D]
    rw [hu, hv]
    push_cast; ring
  have hevBO : avg c.sBO (fun q => ev3 (dirPoly sc 0 1 3 n g ff dg df σ)
      (nx sc 0 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 3 (dot3 q.1 q.2))) =
      avg c.sBO E + (σ : ℝ) * avg c.sBO D := by
    rw [← avg_mul, ← avg_add]; apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 0 1 3 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [dirPoly, ev3_lin3, ev3_mul, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E, D]
    rw [hu, hv, nx3]
    push_cast; ring
  have hevOO : avg c.sOO (fun q => ev3 (dirPoly sc 1 1 4 n g ff dg df σ)
      (nx sc 1 (dot3 c.y q.1)) (nx sc 1 (dot3 c.y q.2)) (nx sc 4 (dot3 q.1 q.2))) =
      avg c.sOO E + (σ : ℝ) * avg c.sOO D := by
    rw [← avg_mul, ← avg_add]; apply avg_congr; intro q _
    obtain ⟨hu, hv, -⟩ := uvt3_val sc h 1 1 4 (by norm_num) (by norm_num) (by norm_num) (dot3 c.y q.1) (dot3 c.y q.2) (dot3 q.1 q.2)
    simp only [dirPoly, ev3_lin3, ev3_mul, ev3_tou3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E, D]
    rw [hu, hv, nx4]
    push_cast; ring
  rw [hevBB, hevBO, hevOO]
  have hz : (3 / 55 : ℝ) * avg c.sBB D + (24 / 55 : ℝ) * avg c.sBO D + (28 / 55 : ℝ) * avg c.sOO D = 0 :=
    dirichlet_tang_zero c hy hst
  have hE_BB : 0 ≤ avg c.sBB E := avg_nonneg _ _ (fun q hq => by
    obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq; exact hpt _ (hy.hBB a a' hne))
  have hE_BO : 0 ≤ avg c.sBO E := avg_nonneg _ _ (fun q hq => by
    simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at hq; obtain ⟨a, -, m, -, rfl⟩ := hq
    exact hpt _ (by rw [← nx3]; exact hy.hBO a m))
  have hE_OO : 0 ≤ avg c.sOO E := avg_nonneg _ _ (fun q hq => by
    simp only [Cfg3.sOO, List.mem_map] at hq; obtain ⟨p, hp, rfl⟩ := hq
    exact hpt _ (by rw [← nx4]; exact hy.hOO p.1 p.2 (mem_pairsNe hp)))
  have hD0 : (σ : ℝ) * ((3 / 55 : ℝ) * avg c.sBB D + (24 / 55 : ℝ) * avg c.sBO D + (28 / 55 : ℝ) * avg c.sOO D) = 0 := by
    rw [hz, mul_zero]
  push_cast
  linarith only [hE_BB, hE_BO, hE_OO, hD0]

end Thomson.Cap3
