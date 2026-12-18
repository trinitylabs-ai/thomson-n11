import Circle731
import Interval731

/-! Integer endpoint checks for the tangent circle in DERIVATION.md §4. -/
namespace Thomson.R731

set_option maxHeartbeats 800000

-- After clearing the positive denominators, all tests are integer comparisons.
private def checkC (v c : Iv) : Bool :=
  decide (c.lo * (scale^2 + v.hi^2) ≤ scale * (scale^2 - v.hi^2) ∧
    scale * (scale^2 - v.lo^2) ≤ c.hi * (scale^2 + v.lo^2))

private def checkS (v b : Iv) : Bool :=
  decide (b.lo * (scale^2 + v.lo^2) ≤ 2*scale^2*v.lo ∧
    2*scale^2*v.hi ≤ b.hi * (scale^2 + v.hi^2))

private def checkTurn (q : Fin 4) (v c b : Iv) : Bool :=
  ![checkC v c && checkS v b,
    checkC v b && checkS v c.neg,
    checkC v c.neg && checkS v b.neg,
    checkC v b.neg && checkS v c] q

private def checkG (t g : Iv) : Bool :=
  decide (37*scale ≤ 100*t.lo ∧ 100*t.hi ≤ 47*scale ∧ 0 ≤ g.hi ∧
    4*g.lo^2 ≤ t.lo * (4*scale - t.lo) ∧
    t.hi * (4*scale - t.hi) ≤ 4*g.hi^2)

/-- Closed input box and outward enclosures of the radial and two chart components. -/
def arcOK (q : Fin 4) (t v g c b : Iv) : Bool :=
  checkG t g && decide (0 ≤ v.lo ∧ v.hi ≤ scale) && checkTurn q v c b

private theorem checkC_sound {v c : Iv} {y : ℝ} (h : checkC v c = true)
    (hl : 0 ≤ val v.lo) (hu : val v.hi ≤ 1) (hy : v.Holds y) : c.Holds (arcC y) := by
  unfold checkC at h
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  have hl' : val c.lo ≤ arcC (val v.hi) := by
    have h' : (c.lo:ℝ) * ((scale:ℝ)^2 + (v.hi:ℝ)^2) ≤
        (scale:ℝ) * ((scale:ℝ)^2 - (v.hi:ℝ)^2) := by exact_mod_cast h1
    unfold arcC
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  have hu' : arcC (val v.lo) ≤ val c.hi := by
    have h' : (scale:ℝ) * ((scale:ℝ)^2 - (v.lo:ℝ)^2) ≤
        (c.hi:ℝ) * ((scale:ℝ)^2 + (v.lo:ℝ)^2) := by exact_mod_cast h2
    unfold arcC
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  exact ⟨hl'.trans (arcC_anti (hl.trans hy.1) hy.2 hu),
    (arcC_anti hl hy.1 (hy.2.trans hu)).trans hu'⟩

private theorem checkS_sound {v b : Iv} {y : ℝ} (h : checkS v b = true)
    (hl : 0 ≤ val v.lo) (hu : val v.hi ≤ 1) (hy : v.Holds y) : b.Holds (arcS y) := by
  unfold checkS at h
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  have hl' : val b.lo ≤ arcS (val v.lo) := by
    have h' : (b.lo:ℝ) * ((scale:ℝ)^2 + (v.lo:ℝ)^2) ≤
        2*(scale:ℝ)^2*(v.lo:ℝ) := by exact_mod_cast h1
    unfold arcS
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  have hu' : arcS (val v.hi) ≤ val b.hi := by
    have h' : 2*(scale:ℝ)^2*(v.hi:ℝ) ≤
        (b.hi:ℝ) * ((scale:ℝ)^2 + (v.hi:ℝ)^2) := by exact_mod_cast h2
    unfold arcS
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  exact ⟨hl'.trans (arcS_mono hl hy.1 (hy.2.trans hu)),
    (arcS_mono (hl.trans hy.1) hy.2 hu).trans hu'⟩

private theorem inv_neg_holds {a : Iv} {z : ℝ} (h : a.neg.Holds z) : a.Holds (-z) := by
  have h' := ivNeg h
  simpa only [Iv.neg, neg_neg] using h'

private theorem checkTurn_sound {q : Fin 4} {v c b : Iv} {y : ℝ}
    (h : checkTurn q v c b = true)
    (hl : 0 ≤ val v.lo) (hu : val v.hi ≤ 1) (hy : v.Holds y) :
    c.Holds (turnC q y) ∧ b.Holds (turnS q y) := by
  fin_cases q
  · change (checkC v c && checkS v b) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨checkC_sound h1 hl hu hy, checkS_sound h2 hl hu hy⟩
  · change (checkC v b && checkS v c.neg) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨inv_neg_holds (checkS_sound h2 hl hu hy), checkC_sound h1 hl hu hy⟩
  · change (checkC v c.neg && checkS v b.neg) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨inv_neg_holds (checkC_sound h1 hl hu hy),
      inv_neg_holds (checkS_sound h2 hl hu hy)⟩
  · change (checkC v b.neg && checkS v c) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨checkS_sound h2 hl hu hy, inv_neg_holds (checkC_sound h1 hl hu hy)⟩

private theorem radial_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0.47) :
    a*(1-a/4) ≤ b*(1-b/4) := by
  have h : 0 ≤ 4-a-b := by linarith only [hab,hb]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) h]

private theorem checkG_sound {t g : Iv} {x : ℝ} (h : checkG t g = true)
    (hx : t.Holds x) : g.Holds (Real.sqrt (x*(1-x/4))) := by
  unfold checkG at h
  obtain ⟨_,ht,hi,h1,h2⟩ := of_decide_eq_true h
  have hu : val t.hi ≤ 0.47 := by
    have h' : 100*(t.hi:ℝ) ≤ 47*(scale:ℝ) := by exact_mod_cast ht
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  have hpos : 0 ≤ val g.hi := by
    have hv := val_mono hi
    rwa [show val 0 = 0 by norm_num [val]] at hv
  have hl' : (val g.lo)^2 ≤ val t.lo*(1-val t.lo/4) := by
    have h' : 4*(g.lo:ℝ)^2 ≤ (t.lo:ℝ) * (4*(scale:ℝ) - (t.lo:ℝ)) := by exact_mod_cast h1
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  have hu' : val t.hi*(1-val t.hi/4) ≤ (val g.hi)^2 := by
    have h' : (t.hi:ℝ) * (4*(scale:ℝ) - (t.hi:ℝ)) ≤ 4*(g.hi:ℝ)^2 := by exact_mod_cast h2
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  exact ⟨Real.le_sqrt_of_sq_le (hl'.trans (radial_mono hx.1 (hx.2.trans hu))),
    Real.sqrt_le_iff.mpr ⟨hpos,(radial_mono hx.2 hu).trans hu'⟩⟩

/-- Successful integer tests enclose all three components at every point of the box. -/
theorem arcOK_sound {q : Fin 4} {t v g c b : Iv} {x y : ℝ}
    (ok : arcOK q t v g c b = true) (ht : t.Holds x) (hv : v.Holds y) :
    g.Holds (Real.sqrt (x*(1-x/4))) ∧ c.Holds (turnC q y) ∧ b.Holds (turnS q y) := by
  simp only [arcOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hg,hl,hu⟩,hcs⟩ := ok
  have hl' := val_mono hl
  have hu' := val_mono hu
  rw [show val 0 = 0 by norm_num [val]] at hl'
  rw [show val scale = 1 by norm_num [val,scale]] at hu'
  exact ⟨checkG_sound hg ht, checkTurn_sound hcs hl' hu' hv⟩

end Thomson.R731

#print axioms Thomson.R731.arcOK_sound
#check Thomson.R731.arcOK_sound
