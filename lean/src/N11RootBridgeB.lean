import Mathlib
import N11RootBridgeA
import N11RootKernelA

/-!
# N=11 root bridge, part B: the expression sum is the chart energy

* `energy_eq`: `Thomson.energy (configuration z)` equals the value of the sum
  of the 55 pair expressions at `ext z`, for every chart parameter `z`;
* `terms_vars`: all variables of the terms are below 19;
* `box_mem`: a parameter vector in a cube around the chart center lies in
  the corresponding fixed-point box;
* `rho_table`: the literal table encloses the named constants.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet ThomsonN11ChartData ThomsonNormalizedSphereChart
open scoped Matrix

noncomputable section

/-- Value of an expression at chart parameters `z`. -/
def val (e : Expr) (z : Parameters) : ℝ := (e.sj rho).v (ext z)

theorem val_const (n : ℤ) (z : Parameters) : val (.const n) z = (n : ℝ) / (S : ℝ) := rfl
theorem val_atom (k : ℕ) (z : Parameters) : val (.atom k) z = rho k := rfl
theorem val_var (k : ℕ) (z : Parameters) : val (.var k) z = ext z k := rfl
theorem val_add (a b : Expr) (z : Parameters) : val (.add a b) z = val a z + val b z := rfl
theorem val_sub (a b : Expr) (z : Parameters) : val (.sub a b) z = val a z - val b z := rfl
theorem val_mul (a b : Expr) (z : Parameters) : val (.mul a b) z = val a z * val b z := rfl
theorem val_sq (a : Expr) (z : Parameters) : val (.sq a) z = (val a z) ^ 2 :=
  (sq (val a z)).symm
theorem val_sqrt (a : Expr) (z : Parameters) : val (.sqrt a) z = Real.sqrt (val a z) := rfl
theorem val_inv (a : Expr) (z : Parameters) : val (.inv a) z = (val a z)⁻¹ := rfl

theorem one_val : ((S : ℤ) : ℝ) / (S : ℝ) = 1 := div_self S_real_pos.ne'
theorem zero_val : ((0 : ℤ) : ℝ) / (S : ℝ) = 0 := by simp

theorem ext_lt (z : Parameters) {k : ℕ} (h : k < 19) : ext z k = z ⟨k, h⟩ := by
  simp [ext, h]

/-- The three coordinates of point `i` of the expression chart. -/
def pv (i : ℕ) (z : Parameters) : Point :=
  ![val (pointE i).x z, val (pointE i).y z, val (pointE i).z z]

theorem pv_zero (z : Parameters) : pv 0 z = configuration z 0 := by
  rw [ThomsonN11Stationarity.configuration_zero]
  ext k
  fin_cases k <;> simp [pv, pointE, val_const, north, one_val]

theorem pv_one (z : Parameters) : pv 1 z = configuration z 1 := by
  rw [ThomsonN11Stationarity.configuration_one]
  have h0 : rho 0 = meridianBase 0 := rho_meridian 0
  have h1 : rho 1 = meridianBase 1 := rho_meridian 1
  have h2 : rho 2 = meridianBase 2 := rho_meridian 2
  have e0 : ext z 0 = z 0 := ext_lt z (by norm_num)
  ext k
  fin_cases k <;>
    simp [pv, pointE, radial1, val_add, val_mul, val_sqrt, val_sub, val_sq, val_const,
      val_atom, val_var, meridianChart, meridianTangent, e0, h0, h1, h2, one_val]

theorem siteCoord_val (z : Parameters) (s : Fin 9) (k : Fin 3) :
    val (siteCoord s.val k.val) z
      = chart (base s) (tangent s) (second s) (siteParams z s) k := by
  have e1 : ext z (2 * s.val + 1) = siteParams z s 0 := ext_lt z (by omega)
  have e2 : ext z (2 * s.val + 2) = siteParams z s 1 := ext_lt z (by omega)
  simp only [siteCoord, radial2, val_add, val_mul, val_sqrt, val_sub, val_sq, val_const,
    val_atom, val_var, rho_base s k, rho_tangent s k, rho_second s k, e1, e2, one_val]
  simp only [chart, radicand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem pv_site (z : Parameters) (s : Fin 9) :
    pv (s.val + 2) z = configuration z (siteIndex s) := by
  rw [ThomsonN11Stationarity.configuration_site]
  ext k
  fin_cases k
  · exact siteCoord_val z s 0
  · exact siteCoord_val z s 1
  · exact siteCoord_val z s 2

theorem pv_all (z : Parameters) : ∀ i : Fin 11, pv i.val z = configuration z i :=
  ThomsonN11Stationarity.forall_point (P := fun i => pv i.val z = configuration z i)
    (pv_zero z) (pv_one z) (fun s => pv_site z s)

theorem pair_val (z : Parameters) (i j : Fin 11) :
    val (pairExpr i.val j.val) z
      = 1 / Real.sqrt (Thomson.sqDistance (configuration z i) (configuration z j)) := by
  rw [← pv_all z i, ← pv_all z j]
  simp only [pairExpr, val_inv, val_sqrt, val_add, val_sq, val_sub, Thomson.sqDistance,
    Fin.sum_univ_three, one_div]
  rfl

theorem total_val_list (z : Parameters) : ∀ l : List (ℕ × ℕ),
    (totalSJ rho (l.map pairTerm)).v (ext z)
      = (l.map (fun p => val (pairExpr p.1 p.2) z)).sum
  | [] => by
      simp [totalSJ, SJ.const]
  | p :: l => by
      have ih := total_val_list z l
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      rfl

theorem pair_sum (G : ℕ → ℕ → ℝ) :
    (pairIdx.map (fun p => G p.1 p.2)).sum
      = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, if i < j then G i j else 0 := by
  simp only [pairIdx, pairIdx1, pairIdx2, pairIdx3, pairIdx4, pairIdx5, pairIdx6,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num <;> ring

/-- The sum of the 55 pair expressions is the chart energy. -/
theorem energy_eq (z : Parameters) :
    Thomson.energy (configuration z) = (totalSJ rho terms).v (ext z) := by
  calc Thomson.energy (configuration z)
      = ∑ i : Fin 11, ∑ j : Fin 11,
          if (i : ℕ) < (j : ℕ) then val (pairExpr i j) z else 0 := by
        unfold Thomson.energy
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases h : i < j
        · rw [if_pos h, if_pos (Fin.lt_def.mp h), pair_val]
        · rw [if_neg h, if_neg (fun h' => h (Fin.lt_def.mpr h'))]
    _ = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
          if i < j then val (pairExpr i j) z else 0 := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun i => ∑ j ∈ Finset.range 11, if i < j then val (pairExpr i j) z else 0) 11]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Fin.sum_univ_eq_sum_range
          (fun j => if (i : ℕ) < j then val (pairExpr i j) z else 0) 11]
    _ = (pairIdx.map (fun p => val (pairExpr p.1 p.2) z)).sum :=
        (pair_sum (fun i j => val (pairExpr i j) z)).symm
    _ = (totalSJ rho terms).v (ext z) := (total_val_list z pairIdx).symm

/-- Every variable of every term is one of the 19 chart parameters. -/
theorem terms_vars : ∀ t, t ∈ terms → ∀ k, k ∈ t.vs → k < 19 := by decide +kernel

/-! ### Boxes -/

theorem nth_map_lt {α β : Type} (f : α → β) (d : α) (d' : β) :
    ∀ (l : List α) (k : ℕ), k < l.length → nth d' (l.map f) k = f (nth d l k)
  | [], k, h => absurd h (Nat.not_lt_zero k)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, h => nth_map_lt f d d' xs k (Nat.lt_of_succ_lt_succ h)

theorem center_length : N11Root.center.length = 19 := rfl

/-- A parameter vector within `r` of the chart center lies in `boxOf rr`
whenever `r * 2^96 ≤ rr`. -/
theorem box_mem (z : Parameters) (rr : ℤ) (r : ℝ) (hr : r * (S : ℝ) ≤ (rr : ℝ))
    (hz : ∀ j, |z j - ThomsonN11ChartData.center j| ≤ r) :
    ∀ k, k < 19 → mem (ext z k) (nth I.zero (boxOf rr) k) := by
  intro k hk
  have hS := S_real_pos
  have hbox : nth I.zero (boxOf rr) k
      = ⟨nth 0 N11Root.center k - rr, nth 0 N11Root.center k + rr⟩ := by
    unfold boxOf
    exact nth_map_lt _ 0 I.zero N11Root.center k (by rw [center_length]; exact hk)
  have hc := center_val ⟨k, hk⟩
  have hzk := abs_le.mp (hz ⟨k, hk⟩)
  rw [hbox, ext_lt z hk]
  simp only [mem]
  push_cast
  have hcS : ((nth 0 N11Root.center k : ℤ) : ℝ)
      = ThomsonN11ChartData.center ⟨k, hk⟩ * (S : ℝ) := by
    rw [← hc]
    field_simp
  rw [hcS]
  constructor <;> nlinarith [hzk.1, hzk.2]

/-! ### The table of named constants -/

theorem table_sound : ∀ (es : List Expr) (T : List I), checkTable es T = true →
    ∀ k t, nthOpt T k = some t → mem (cval (nth (Expr.const 0) es k)) t
  | [], [], _, k, t, h => by simp [nthOpt] at h
  | [], _ :: _, hc, _, _, _ => by simp [checkTable] at hc
  | _ :: _, [], hc, _, _, _ => by simp [checkTable] at hc
  | e :: es, t0 :: T, hc, k, t, h => by
      simp only [checkTable, Bool.and_eq_true] at hc
      obtain ⟨⟨hok, hin⟩, hrest⟩ := hc
      cases k with
      | zero =>
          have ht : t0 = t := Option.some.inj h
          subst ht
          have hs := eval_sound (N := 0) (ρ := fun _ => 0) (z := fun _ => 0)
            ⟨false, [], [], []⟩ (fun k t h => by simp [nthOpt] at h)
            (fun k x h => by simp [lookupVar] at h) (fun k hk => by simp at hk) e hok
          exact mem_within hs.2.v hin
      | succ k => exact table_sound es T hrest k t h

theorem rho_table : ∀ k t, nthOpt tableLit k = some t → mem (rho k) t :=
  table_sound atomExprs tableLit table_ok

end

end N11Root

#print axioms N11Root.energy_eq
#print axioms N11Root.terms_vars
#print axioms N11Root.box_mem
#print axioms N11Root.rho_table
