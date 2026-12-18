import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Thomson.R731
def scale : Int := 1000000000000
noncomputable def val (n : Int) : ℝ := n / (scale : ℝ)
structure Iv where
  lo : Int
  hi : Int
def Iv.Holds (a : Iv) (x : ℝ) := val a.lo ≤ x ∧ x ≤ val a.hi
def Iv.pt (n : Int) : Iv := ⟨n,n⟩
def Iv.neg (a : Iv) : Iv := ⟨-a.hi,-a.lo⟩
def Iv.add (a b : Iv) : Iv := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Iv.sub (a b : Iv) : Iv := a.add b.neg
def Iv.mul (a b : Iv) : Iv :=
  let u := a.lo*b.lo
  let v := a.lo*b.hi
  let w := a.hi*b.lo
  let z := a.hi*b.hi
  ⟨min (min u v) (min w z) / scale, -(-(max (max u v) (max w z)) / scale)⟩
def Iv.squareLo (a : Iv) : Int :=
  let k := max 0 (max a.lo (-a.hi))
  k*k / scale
def Iv.posLo (a : Iv) : Int :=
  let k := max 0 a.lo
  k*k / scale

theorem val_mono {x y : Int} (h : x ≤ y) : val x ≤ val y := by
  unfold val
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [scale])
theorem val_add (x y : Int) : val (x+y) = val x + val y := by
  simp [val, add_div]
theorem val_neg (x : Int) : val (-x) = -val x := by simp [val, neg_div]
theorem ptH (n : Int) : (Iv.pt n).Holds (val n) := ⟨le_rfl,le_rfl⟩
theorem ivAdd {a b : Iv} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.add b).Holds (x+y) := by
  simp only [Iv.Holds, Iv.add, val_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩
theorem ivNeg {a : Iv} {x : ℝ} (ha : a.Holds x) : a.neg.Holds (-x) := by
  simp only [Iv.Holds, Iv.neg, val_neg]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩
theorem ivSub {a b : Iv} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.sub b).Holds (x-y) := ivAdd ha (ivNeg hb)
theorem ivFloor {k a b : Int} (h : k ≤ a*b) : val (k/scale) ≤ val a * val b := by
  have he : k/scale * scale ≤ a*b := le_trans (Int.ediv_mul_le _ (by norm_num [scale])) h
  have hz : (0:ℝ) < scale := by norm_num [scale]
  have he' : ((k/scale : Int) : ℝ) * scale ≤ (a : ℝ)*b := by exact_mod_cast he
  unfold val
  rw [div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right hz]
  exact (le_div_iff₀ hz).mpr he'
theorem ivCeil {k a b : Int} (h : a*b ≤ k) : val a * val b ≤ val (-(-k/scale)) := by
  have e := ivFloor (k := -k) (a := -a) (b := b) (by rw [neg_mul]; exact neg_le_neg h)
  rw [val_neg] at e ⊢
  linarith
private theorem corners {a b c d x y z : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (p : z ≤ a*c) (q : z ≤ a*d) (r : z ≤ b*c) (s : z ≤ b*d) : z ≤ x*y := by
  rcases le_total 0 x with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.1 h)
    rcases le_total 0 c with hc|hc
    · exact p.trans (mul_le_mul_of_nonneg_right hx.1 hc)
    · exact r.trans (mul_le_mul_of_nonpos_right hx.2 hc)
  · refine le_trans ?_ (mul_le_mul_of_nonpos_left hy.2 h)
    rcases le_total 0 d with hd|hd
    · exact q.trans (mul_le_mul_of_nonneg_right hx.1 hd)
    · exact s.trans (mul_le_mul_of_nonpos_right hx.2 hd)
theorem ivMul {a b : Iv} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  constructor
  · exact corners ha hb (ivFloor (by simp [Iv.mul, min_le_iff]))
      (ivFloor (by simp [Iv.mul, min_le_iff])) (ivFloor (by simp [Iv.mul, min_le_iff]))
      (ivFloor (by simp [Iv.mul, min_le_iff]))
  · let k := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
    have h1 := ivCeil (a:=a.lo) (b:=b.lo) (k:=k) (by simp [k, le_max_iff])
    have h2 := ivCeil (a:=a.lo) (b:=b.hi) (k:=k) (by simp [k, le_max_iff])
    have h3 := ivCeil (a:=a.hi) (b:=b.lo) (k:=k) (by simp [k, le_max_iff])
    have h4 := ivCeil (a:=a.hi) (b:=b.hi) (k:=k) (by simp [k, le_max_iff])
    have hl : -val (-(-k/scale)) ≤ (-x)*y :=
      corners (a:=-val a.hi) (b:=-val a.lo) ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩ hb
        (by rw [neg_mul];exact neg_le_neg h3) (by rw [neg_mul]; exact neg_le_neg h4)
        (by rw [neg_mul];exact neg_le_neg h1) (by rw [neg_mul]; exact neg_le_neg h2)
    rw [neg_mul] at hl
    exact neg_le_neg_iff.mp hl
theorem ivSquare {a : Iv} {x : ℝ} (ha : a.Holds x) : val a.squareLo ≤ x^2 := by
  let k := max 0 (max a.lo (-a.hi))
  have h : 0 ≤ val k := by
    have h0 : val 0 = 0 := by norm_num [val]
    exact h0.symm.le.trans (val_mono (le_max_left _ _))
  have h' : val k ≤ |x| := by
    unfold k
    rcases max_choice (0:Int) (max a.lo (-a.hi)) with h0|h0 <;> rw [h0]
    · simpa [val] using (abs_nonneg x)
    rcases max_choice a.lo (-a.hi) with e|e <;> rw [e]
    · exact ha.1.trans (le_abs_self x)
    · rw [val_neg]; exact (neg_le_neg ha.2).trans (neg_le_abs x)
  exact (ivFloor (a:=k) (b:=k) le_rfl).trans (by rw [←sq, ←sq_abs x];exact pow_le_pow_left₀ h h' _)
theorem ivPos {a : Iv} {x : ℝ} (ha : a.Holds x) : val a.posLo ≤ (max 0 x)^2 := by
  let k := max 0 a.lo
  have h0 : val 0 = 0 := by norm_num [val]
  have h : 0 ≤ val k := h0.symm.le.trans (val_mono (le_max_left _ _))
  have h' : val k ≤ max 0 x := by
    rcases max_choice (0:Int) a.lo with e|e <;> unfold k <;> rw [e]
    · rw [h0]; exact le_max_left _ _
    exact ha.1.trans (le_max_right _ _)
  exact (ivFloor (a:=k) (b:=k) le_rfl).trans (by rw [←sq];exact pow_le_pow_left₀ h h' _)
end Thomson.R731
