import EarlyJetBudget

namespace Thomson.EarlyJet.Packed
open Finset Packet Four
noncomputable section
set_option maxHeartbeats 850000

structure Gap (x y a e : ℝ) : Prop where
  lhs : |x| ≤ a
  rhs : |y| ≤ a
  gap : |x-y| ≤ e / (scale:ℝ)

namespace Gap
variable {x y z t a b e f : ℝ}

theorem add (hx : Gap x y a e) (hz : Gap z t b f) :
    Gap (x+z) (y+t) (a+b) (e+f) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add hx.lhs hz.lhs),
    (abs_add_le _ _).trans (add_le_add hx.rhs hz.rhs),?_⟩
  rw [show x+z-(y+t)=x-y+(z-t) by ring,add_div]
  exact (abs_add_le _ _).trans (add_le_add hx.gap hz.gap)

theorem neg (hx : Gap x y a e) : Gap (-x) (-y) a e := by
  refine ⟨by simpa using hx.lhs,by simpa using hx.rhs,?_⟩
  rw [show -x- -y=-(x-y) by ring, abs_neg]
  exact hx.gap

theorem sub (hx : Gap x y a e) (hz : Gap z t b f) :
    Gap (x-z) (y-t) (a+b) (e+f) := by
  rw [sub_eq_add_neg,sub_eq_add_neg y]
  exact hx.add hz.neg

theorem mul (hx : Gap x y a e) (hz : Gap z t b f) :
    Gap (x*z) (y*t) (a*b) (a*f+e*b) := by
  have hp := (abs_nonneg x).trans hx.lhs
  have hq := (abs_nonneg z).trans hz.lhs
  constructor
  · rw [abs_mul]; exact mul_le_mul hx.lhs hz.lhs (abs_nonneg _) hp
  · rw [abs_mul]; exact mul_le_mul hx.rhs hz.rhs (abs_nonneg _) hp
  · rw [show x*z-y*t=x*(z-t)+(x-y)*t by ring,add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,mul_div_assoc]
      exact mul_le_mul hx.lhs hz.gap (abs_nonneg _) hp
    · rw [abs_mul,mul_div_right_comm]
      exact mul_le_mul hx.gap hz.rhs (abs_nonneg _) ((abs_nonneg _).trans hx.gap)

theorem div (hx : Gap x y a e) (b : ℝ) (hb : 0 < b) :
    Gap (x/b) (y/b) (a/b) (e/b) := by
  constructor
  · rw [abs_div,abs_of_pos hb]; exact div_le_div_of_nonneg_right hx.lhs hb.le
  · rw [abs_div,abs_of_pos hb]; exact div_le_div_of_nonneg_right hx.rhs hb.le
  · rw [← sub_div,abs_div,abs_of_pos hb,div_right_comm]
    exact div_le_div_of_nonneg_right hx.gap hb.le

theorem keep (hx : Gap x y a e) {a' e' : ℝ} (ha : a ≤ a') (he : e ≤ e') :
    Gap x y a' e' :=
  ⟨hx.lhs.trans ha,hx.rhs.trans ha,hx.gap.trans (div_le_div_of_nonneg_right he sPos.le)⟩
theorem shrink (hx : Gap x y a e) {a' : ℝ} (ha : |x| ≤ a') (he : e ≤ (scale:ℝ)) :
    Gap x y (a'+1) e := by
  refine ⟨ha.trans (by linarith),?_,hx.gap⟩
  rw [show y=x + -(x-y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_neg]
  exact hx.gap.trans ((div_le_one sPos).mpr he)

theorem sum {n : ℕ} (x y : Fin n → ℝ) (h : ∀ i, Gap (x i) (y i) a e) :
    Gap (∑ i, x i) (∑ i, y i) (n*a) (n*e) := by
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s:=univ) (fun i _ => (h i).lhs)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s:=univ) (fun i _ => (h i).rhs)
  · rw [← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [mul_div_assoc] using sum_le_sum (s:=univ) (fun i _ => (h i).gap)

theorem near1 {A H D : ℤ} (hd : 0 < (D:ℝ)) (ha : |A| ≤ 3 * scale)
    (hn : near D A H) :
    Gap ((H:ℝ)/D) ((A:ℝ)/scale) 4 1 := by
  have hp := sPos
  have h : |(A:ℝ) / scale| ≤ 3 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact_mod_cast ha
  have herr : |(H:ℝ)/D - (A:ℝ)/scale| ≤ 1 / scale := by
    have hl : -(D:ℝ) ≤ (A:ℝ)*D - (scale:ℝ)*H := by exact_mod_cast hn.1
    have hr : (A:ℝ)*D - (scale:ℝ)*H ≤ (D:ℝ) := by exact_mod_cast hn.2
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [hl,hr]
  refine ⟨?_,by linarith,herr⟩
  have h1 : (1:ℝ)/scale ≤ 1 := by norm_num [scale]
  linarith only [abs_sub_le ((H:ℝ)/D) ((A:ℝ)/scale) 0,
    show |(H:ℝ)/D - 0| = |(H:ℝ)/D| by simp,show |(A:ℝ)/scale - 0|=|(A:ℝ)/scale| by simp,
    h1,herr,h]

theorem fixed (a : ℝ) (ha : 0 ≤ a) : Gap a a a 0 :=
  ⟨(abs_of_nonneg ha).le,(abs_of_nonneg ha).le,by simp⟩
end Gap

def eq01 (k : Derivatives) (p : Raw) := Four.q1 k p.dot1
def eq02 (k : Derivatives) (p : Raw) := Four.q2 k p.dot1 p.dot2
def eq03 (k : Derivatives) (p : Raw) := Four.q3 k p.dot1 p.dot2 p.dot3

set_option maxHeartbeats 2000000 in
theorem round_error {k a : Derivatives} {p q : Raw}
    (h1 : Gap k.b1 a.b1 4 1) (h2 : Gap k.b2 a.b2 4 1) (h3 : Gap k.b3 a.b3 4 1)
    (hc : Gap p.c q.c 4 1) (hl : Gap p.l q.l 7 19) (hr : Gap p.w q.w 7 19)
    (hd : Gap p.d q.d 27 342) (hx : Gap p.x q.x 27 342) (hy : Gap p.y q.y 27 342) :
    eq01 a q - 1/10^14 ≤ eq01 k p ∧
    eq02 a q - 1/10^14 ≤ eq02 k p ∧
    eq03 a q - 1/10^14 ≤ eq03 k p := by
  have ht : Gap p.dot1 q.dot1 14 38 := (hl.add hr).keep (by norm_num) (by norm_num)
  have hs : Gap p.dot2 q.dot2 135 1737 :=
    (hd.sub ((hc.mul (hx.add hy)).div 2 (by norm_num))).keep (by norm_num) (by norm_num)
  have tg := Gap.fixed 3 (by norm_num)
  have hv : Gap p.dot3 q.dot3 252 3876 :=
    ((((hx.add (tg.mul hy)).mul hl).add (((tg.mul hx).add hy).mul hr)).neg.div 6
      (by norm_num)).keep (by norm_num) (by norm_num)
  have hq1 : Gap (eq01 k p) (eq01 a q) 56 166 := (h1.mul ht).keep (by norm_num) (by norm_num)
  have hq2 : Gap (eq02 k p) (eq02 a q) 1324 11535 := by
    unfold eq02 Four.q2
    rw [sq,sq]
    exact ((h1.mul hs).add (h2.mul (ht.mul ht))).keep (by norm_num) (by norm_num)
  have hq3 : Gap (eq03 k p) (eq03 a q) 27104 347240 := by
    unfold eq03 Four.q3
    rw [pow_succ, sq, pow_succ q.dot1, sq]
    have g := Gap.fixed 2 (by norm_num)
    exact (((h1.mul hv).add (((g.mul h2).mul ht).mul hs)).add
      (h3.mul ((ht.mul ht).mul ht))).keep (by norm_num) (by norm_num)
  have e1 := (abs_le.mp hq1.gap).1
  have e2 := (abs_le.mp hq2.gap).1
  have e3 := (abs_le.mp hq3.gap).1
  unfold scale at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [e1,e2,e3]

end
end Thomson.EarlyJet.Packed
