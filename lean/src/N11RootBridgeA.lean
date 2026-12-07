import Mathlib
import N11ChartFirstDerivative
import N11RootJets
import IntervalJetRoot

/-!
# N=11 root bridge, part A: the frame data are those of `ThomsonN11ChartData`

The integer data of `N11RootData` (an integer `m` stands for `m / 2^96`) are
shown to be exactly Codex's chart data: hints, axes, center, and from them
the normalized frames `base`, `tangent`, `second`, `meridianBase`.
`rho k` is the real value of the closed expression `atom k`.

The per-index lemmas are generated; each literal is tied to the data list by
`rfl`.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace N11Root
open IJet ThomsonN11ChartData ThomsonNormalizedSphereChart
open scoped Matrix

noncomputable section

/-- Value of a closed expression. -/
def cval (e : Expr) : ℝ := (e.sj (fun _ => 0)).v (fun _ => 0)

theorem cval_const (n : ℤ) : cval (.const n) = (n : ℝ) / (S : ℝ) := rfl
theorem cval_add (a b : Expr) : cval (.add a b) = cval a + cval b := rfl
theorem cval_sub (a b : Expr) : cval (.sub a b) = cval a - cval b := rfl
theorem cval_mul (a b : Expr) : cval (.mul a b) = cval a * cval b := rfl
theorem cval_sqrt (a : Expr) : cval (.sqrt a) = Real.sqrt (cval a) := rfl
theorem cval_inv (a : Expr) : cval (.inv a) = (cval a)⁻¹ := rfl

/-- The three coordinates of a closed vector expression. -/
def V3.cv (v : V3) : Point := ![cval v.x, cval v.y, cval v.z]

theorem dotE_cval (u v : V3) : cval (dotE u v) = dot u.cv v.cv := by
  simp [dotE, cval_add, cval_mul, dot, V3.cv, Fin.sum_univ_three]

theorem normE_cv (q : V3) :
    (normE q).cv = ThomsonNormalizedSphereChart.normalize q.cv := by
  ext k
  fin_cases k <;>
    simp [normE, V3.cv, ThomsonNormalizedSphereChart.normalize, cval_mul, cval_inv,
      cval_sqrt, dotE_cval]

theorem crossE_cv (a b : V3) : (crossE a b).cv = a.cv ⨯₃ b.cv := by
  ext k
  fin_cases k <;> simp [crossE, V3.cv, cross_apply, cval_sub, cval_mul]

/-! ### Hints -/

theorem hintE_lit_0 : hintE 0 = ⟨.const (0), .const (0), .const (79228162514264337593543950336)⟩ := rfl
theorem hint_cv_0 : (hintE 0).cv = hint ⟨0, by norm_num⟩ := by
  rw [hintE_lit_0]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_1 : hintE 1 = ⟨.const (78097231388619870097243111424), .const (0), .const (13338822467483712644903337984)⟩ := rfl
theorem hint_cv_1 : (hintE 1).cv = hint ⟨1, by norm_num⟩ := by
  rw [hintE_lit_1]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_2 : hintE 2 = ⟨.const (-69799349992060087223116103680), .const (23263135865217507613955063808), .const (29393519452236631342023966720)⟩ := rfl
theorem hint_cv_2 : (hintE 2).cv = hint ⟨2, by norm_num⟩ := by
  rw [hintE_lit_2]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_3 : hintE 3 = ⟨.const (26296849720801529202735054848), .const (-2662919742444716163072), .const (-74736720761271400870363267072)⟩ := rfl
theorem hint_cv_3 : (hintE 3).cv = hint ⟨3, by norm_num⟩ := by
  rw [hintE_lit_3]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_4 : hintE 4 = ⟨.const (45914085659674892020714831872), .const (58958113455110740943554215936), .const (-26323740829088271274755489792)⟩ := rfl
theorem hint_cv_4 : (hintE 4).cv = hint ⟨4, by norm_num⟩ := by
  rw [hintE_lit_4]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_5 : hintE 5 = ⟨.const (-48676694825432011000854347776), .const (-57333646083755229002965450752), .const (24910522736408806801618763776)⟩ := rfl
theorem hint_cv_5 : (hintE 5).cv = hint ⟨5, by norm_num⟩ := by
  rw [hintE_lit_5]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_6 : hintE 6 = ⟨.const (34574033005160708013520060416), .const (-58958109140135579076356210688), .const (40070928910677877083586166784)⟩ := rfl
theorem hint_cv_6 : (hintE 6).cv = hint ⟨6, by norm_num⟩ := by
  rw [hintE_lit_6]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_7 : hintE 7 = ⟨.const (6469518580246787390145822720), .const (67271305456162100730616872960), .const (41349951958258159763629015040)⟩ := rfl
theorem hint_cv_7 : (hintE 7).cv = hint ⟨7, by norm_num⟩ := by
  rw [hintE_lit_7]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_8 : hintE 8 = ⟨.const (19827339973536409918799609856), .const (-67271308133162901564167290880), .const (-36858505490775652467306659840)⟩ := rfl
theorem hint_cv_8 : (hintE 8).cv = hint ⟨8, by norm_num⟩ := by
  rw [hintE_lit_8]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_9 : hintE 9 = ⟨.const (-37649091365968504033537687552), .const (57333646392517821520091807744), .const (-39654768263619534646493052928)⟩ := rfl
theorem hint_cv_9 : (hintE 9).cv = hint ⟨9, by norm_num⟩ := by
  rw [hintE_lit_9]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_lit_10 : hintE 10 = ⟨.const (-56086338622412719386995458048), .const (-23263135253483166649198575616), .const (-50894507498323294793739796480)⟩ := rfl
theorem hint_cv_10 : (hintE 10).cv = hint ⟨10, by norm_num⟩ := by
  rw [hintE_lit_10]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, hint, S]

theorem hintE_cv (i : Fin 11) : (hintE i.val).cv = hint i := by
  fin_cases i
  · exact hint_cv_0
  · exact hint_cv_1
  · exact hint_cv_2
  · exact hint_cv_3
  · exact hint_cv_4
  · exact hint_cv_5
  · exact hint_cv_6
  · exact hint_cv_7
  · exact hint_cv_8
  · exact hint_cv_9
  · exact hint_cv_10


/-! ### Axes -/

theorem axisE_lit_0 : axisE 0 = ⟨.const 0, .const S, .const 0⟩ := rfl
theorem axis_cv_0 : (axisE 0).cv = axis ⟨0, by norm_num⟩ := by
  rw [axisE_lit_0]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_1 : axisE 1 = ⟨.const 0, .const S, .const 0⟩ := rfl
theorem axis_cv_1 : (axisE 1).cv = axis ⟨1, by norm_num⟩ := by
  rw [axisE_lit_1]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_2 : axisE 2 = ⟨.const 0, .const 0, .const S⟩ := rfl
theorem axis_cv_2 : (axisE 2).cv = axis ⟨2, by norm_num⟩ := by
  rw [axisE_lit_2]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_3 : axisE 3 = ⟨.const 0, .const 0, .const S⟩ := rfl
theorem axis_cv_3 : (axisE 3).cv = axis ⟨3, by norm_num⟩ := by
  rw [axisE_lit_3]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_4 : axisE 4 = ⟨.const S, .const 0, .const 0⟩ := rfl
theorem axis_cv_4 : (axisE 4).cv = axis ⟨4, by norm_num⟩ := by
  rw [axisE_lit_4]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_5 : axisE 5 = ⟨.const S, .const 0, .const 0⟩ := rfl
theorem axis_cv_5 : (axisE 5).cv = axis ⟨5, by norm_num⟩ := by
  rw [axisE_lit_5]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_6 : axisE 6 = ⟨.const S, .const 0, .const 0⟩ := rfl
theorem axis_cv_6 : (axisE 6).cv = axis ⟨6, by norm_num⟩ := by
  rw [axisE_lit_6]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_7 : axisE 7 = ⟨.const S, .const 0, .const 0⟩ := rfl
theorem axis_cv_7 : (axisE 7).cv = axis ⟨7, by norm_num⟩ := by
  rw [axisE_lit_7]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_lit_8 : axisE 8 = ⟨.const 0, .const S, .const 0⟩ := rfl
theorem axis_cv_8 : (axisE 8).cv = axis ⟨8, by norm_num⟩ := by
  rw [axisE_lit_8]
  ext k
  fin_cases k <;> norm_num [V3.cv, cval_const, axis, S]

theorem axisE_cv (s : Fin 9) : (axisE s.val).cv = axis s := by
  fin_cases s
  · exact axis_cv_0
  · exact axis_cv_1
  · exact axis_cv_2
  · exact axis_cv_3
  · exact axis_cv_4
  · exact axis_cv_5
  · exact axis_cv_6
  · exact axis_cv_7
  · exact axis_cv_8


/-! ### Center -/

theorem center_lit_0 : nth 0 N11Root.center 0 = (7343882974439178567680 : ℤ) := rfl
theorem center_val_0 : ((nth 0 N11Root.center 0 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨0, by norm_num⟩ := by
  rw [center_lit_0]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_1 : nth 0 N11Root.center 1 = (-3329856685163969970176 : ℤ) := rfl
theorem center_val_1 : ((nth 0 N11Root.center 1 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨1, by norm_num⟩ := by
  rw [center_lit_1]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_2 : nth 0 N11Root.center 2 = (631686478381512720384 : ℤ) := rfl
theorem center_val_2 : ((nth 0 N11Root.center 2 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨2, by norm_num⟩ := by
  rw [center_lit_2]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_3 : nth 0 N11Root.center 3 = (-2994675512994948579328 : ℤ) := rfl
theorem center_val_3 : ((nth 0 N11Root.center 3 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨3, by norm_num⟩ := by
  rw [center_lit_3]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_4 : nth 0 N11Root.center 4 = (2662919742444713934848 : ℤ) := rfl
theorem center_val_4 : ((nth 0 N11Root.center 4 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨4, by norm_num⟩ := by
  rw [center_lit_4]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_5 : nth 0 N11Root.center 5 = (-3353786517755752808448 : ℤ) := rfl
theorem center_val_5 : ((nth 0 N11Root.center 5 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨5, by norm_num⟩ := by
  rw [center_lit_5]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_6 : nth 0 N11Root.center 6 = (4376165299972091609088 : ℤ) := rfl
theorem center_val_6 : ((nth 0 N11Root.center 6 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨6, by norm_num⟩ := by
  rw [center_lit_6]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_7 : nth 0 N11Root.center 7 = (5534105300246003712 : ℤ) := rfl
theorem center_val_7 : ((nth 0 N11Root.center 7 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨7, by norm_num⟩ := by
  rw [center_lit_7]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_8 : nth 0 N11Root.center 8 = (1668240509259745984512 : ℤ) := rfl
theorem center_val_8 : ((nth 0 N11Root.center 8 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨8, by norm_num⟩ := by
  rw [center_lit_8]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_9 : nth 0 N11Root.center 9 = (5057319738331440545792 : ℤ) := rfl
theorem center_val_9 : ((nth 0 N11Root.center 9 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨9, by norm_num⟩ := by
  rw [center_lit_9]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_10 : nth 0 N11Root.center 10 = (-1548047595750303858688 : ℤ) := rfl
theorem center_val_10 : ((nth 0 N11Root.center 10 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨10, by norm_num⟩ := by
  rw [center_lit_10]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_11 : nth 0 N11Root.center 11 = (-502733811918468677632 : ℤ) := rfl
theorem center_val_11 : ((nth 0 N11Root.center 11 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨11, by norm_num⟩ := by
  rw [center_lit_11]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_12 : nth 0 N11Root.center 12 = (-6155712935125014282240 : ℤ) := rfl
theorem center_val_12 : ((nth 0 N11Root.center 12 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨12, by norm_num⟩ := by
  rw [center_lit_12]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_13 : nth 0 N11Root.center 13 = (4072145956382255480832 : ℤ) := rfl
theorem center_val_13 : ((nth 0 N11Root.center 13 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨13, by norm_num⟩ := by
  rw [center_lit_13]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_14 : nth 0 N11Root.center 14 = (131258504653901594624 : ℤ) := rfl
theorem center_val_14 : ((nth 0 N11Root.center 14 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨14, by norm_num⟩ := by
  rw [center_lit_14]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_15 : nth 0 N11Root.center 15 = (-3599425046154803216384 : ℤ) := rfl
theorem center_val_15 : ((nth 0 N11Root.center 15 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨15, by norm_num⟩ := by
  rw [center_lit_15]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_16 : nth 0 N11Root.center 16 = (3434996620491888721920 : ℤ) := rfl
theorem center_val_16 : ((nth 0 N11Root.center 16 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨16, by norm_num⟩ := by
  rw [center_lit_16]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_17 : nth 0 N11Root.center 17 = (949739075092888551424 : ℤ) := rfl
theorem center_val_17 : ((nth 0 N11Root.center 17 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨17, by norm_num⟩ := by
  rw [center_lit_17]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_lit_18 : nth 0 N11Root.center 18 = (-1271628424561129684992 : ℤ) := rfl
theorem center_val_18 : ((nth 0 N11Root.center 18 : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center ⟨18, by norm_num⟩ := by
  rw [center_lit_18]
  norm_num [ThomsonN11ChartData.center, S]

theorem center_val (j : Fin 19) : ((nth 0 N11Root.center j.val : ℤ) : ℝ) / (S : ℝ)
    = ThomsonN11ChartData.center j := by
  fin_cases j
  · exact center_val_0
  · exact center_val_1
  · exact center_val_2
  · exact center_val_3
  · exact center_val_4
  · exact center_val_5
  · exact center_val_6
  · exact center_val_7
  · exact center_val_8
  · exact center_val_9
  · exact center_val_10
  · exact center_val_11
  · exact center_val_12
  · exact center_val_13
  · exact center_val_14
  · exact center_val_15
  · exact center_val_16
  · exact center_val_17
  · exact center_val_18


/-! ### Frames -/

theorem baseE_cv (s : Fin 9) : (baseE s.val).cv = base s := by
  have h : (hintE (s.val + 2)).cv = hint (siteIndex s) := hintE_cv (siteIndex s)
  simp only [baseE, normE_cv, h]
  rfl

theorem tangentE_cv (s : Fin 9) : (tangentE s.val).cv = tangent s := by
  have h : (hintE (s.val + 2)).cv = hint (siteIndex s) := hintE_cv (siteIndex s)
  simp only [tangentE, normE_cv, crossE_cv, axisE_cv, h]
  rfl

theorem secondE_cv (s : Fin 9) : (secondE s.val).cv = second s := by
  simp only [secondE, crossE_cv, baseE_cv, tangentE_cv]
  rfl

theorem meridian_cv : (normE (hintE 1)).cv = meridianBase := by
  have h : (hintE 1).cv = hint 1 := hintE_cv 1
  rw [normE_cv, h]
  rfl

/-! ### The named constants -/

/-- The real value of `atom k`. -/
def rho (k : ℕ) : ℝ := cval (nth (Expr.const 0) atomExprs k)

theorem atom_site (s c : ℕ) (hs : s < 9) (hc : c < 9) :
    nth (Expr.const 0) atomExprs (3 + 9 * s + c) = nth (Expr.const 0) (siteAtoms s) c := by
  interval_cases s <;> interval_cases c <;> rfl

theorem rho_meridian (k : Fin 3) : rho k.val = meridianBase k := by
  rw [← meridian_cv]
  fin_cases k <;> rfl

theorem rho_base (s : Fin 9) (k : Fin 3) : rho (3 + 9 * s.val + k.val) = base s k := by
  have h := atom_site s.val k.val s.isLt (by omega)
  rw [rho, h, ← baseE_cv s]
  fin_cases k <;> rfl

theorem rho_tangent (s : Fin 9) (k : Fin 3) :
    rho (3 + 9 * s.val + 3 + k.val) = tangent s k := by
  have h := atom_site s.val (3 + k.val) s.isLt (by omega)
  rw [rho, show 3 + 9 * s.val + 3 + k.val = 3 + 9 * s.val + (3 + k.val) by ring, h,
    ← tangentE_cv s]
  fin_cases k <;> rfl

theorem rho_second (s : Fin 9) (k : Fin 3) :
    rho (3 + 9 * s.val + 6 + k.val) = second s k := by
  have h := atom_site s.val (6 + k.val) s.isLt (by omega)
  rw [rho, show 3 + 9 * s.val + 6 + k.val = 3 + 9 * s.val + (6 + k.val) by ring, h,
    ← secondE_cv s]
  fin_cases k <;> rfl

end

end N11Root

#print axioms N11Root.hintE_cv
#print axioms N11Root.center_val
#print axioms N11Root.rho_base
#print axioms N11Root.rho_tangent
#print axioms N11Root.rho_second
#print axioms N11Root.rho_meridian
