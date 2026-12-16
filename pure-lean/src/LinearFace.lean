import GraphSeven

namespace Thomson.Graph18.Linear
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real

/- For a negative angular price use its magnitude times the supplementary
angle. The fixed π shift is included in the target. -/
structure Plane where
  dx : ℤ
  dy : ℤ
  dz : ℤ
  ax : ℤ
  ay : ℤ
  az : ℤ
  cap : ℤ

inductive Tree where
  | empty
  | pay (i j k : ℕ)
  | x (s t : Tree)
  | y (s t : Tree)
  | z (s t : Tree)

noncomputable def fee (p : ℤ) (q : ℝ) : ℝ := if p < 0 then (-p:ℝ)*(π-q) else (p:ℝ)*q

def bound (p : Plane) (x y z : ℝ) : Prop :=
  (p.dx:ℝ)*x + (p.dy:ℝ)*y + (p.dz:ℝ)*z +
    fee p.ax (θ x y z) + fee p.ay (θ y x z) + fee p.az (θ z x y) ≤ (p.cap:ℝ)

def maxProd (p a b : ℤ) : ℤ := if p < 0 then p*a else p*b

def checkAngle (p a b c d e f : ℤ) (k : ℕ) : Bool :=
  if p = 0 then true
  else if p < 0 then goodA (-b) (-d) (-c) e f k
  else goodA a c d e f k

def checkPay (p : Plane) (a b c d e f : ℤ) (i j k : ℕ) : Bool :=
  checkAngle p.ax a b c d e f i && checkAngle p.ay c d a b e f j &&
  checkAngle p.az e f a b c d k &&
  decide (1024*(maxProd p.dx a b + maxProd p.dy c d + maxProd p.dz e f)
    + 2^72*(|p.ax| *(i:ℤ) + |p.ay| *(j:ℤ) + |p.az| *(k:ℤ)) ≤ 2^72*1024*p.cap)

def eval (t : Tree) (p : Plane) (a b c d e f : ℤ) : Bool :=
  match t with
  | .empty => bad a b c d e f
  | .pay i j k => checkPay p a b c d e f i j k
  | .x s t => eval s p a ((a+b)/2) c d e f && eval t p ((a+b)/2) b c d e f
  | .y s t => eval s p a b c ((c+d)/2) e f && eval t p a b ((c+d)/2) d e f
  | .z s t => eval s p a b c d e ((e+f)/2) && eval t p a b c d ((e+f)/2) f

set_option maxHeartbeats 1400000

variable {a b c d e f : ℤ} {x y z : ℝ} {p : Plane} {i j k : ℕ}

private theorem reflect (h : Inside a b x) : Inside (-b) (-a) (-x) := by
  unfold Inside at *
  push_cast
  constructor <;> linarith

theorem complement (x y z : ℝ) : θ (-x) (-y) z = π - θ x y z := by
  unfold θ
  rw [neg_sq,show -x - -y*z = -(x-y*z) by ring,neg_div,arccos_neg]

theorem fee_upper (s : ℤ) (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (h : checkAngle s a b c d e f k = true) :
    fee s (θ x y z) ≤ |(s:ℝ)| *((k:ℝ)/1024) := by
  by_cases h0 : s = 0
  · simp [h0,fee]
  by_cases hn : s < 0
  · simp only [checkAngle,if_neg h0,if_pos hn] at h
    have h' := angle_le (reflect hx) (reflect hy) hz h
    rw [complement] at h'
    have hn' : (s:ℝ) < 0 := by exact_mod_cast hn
    rw [fee,if_pos hn,abs_of_neg hn']
    exact mul_le_mul_of_nonneg_left h' (neg_nonneg.mpr hn'.le)
  · simp only [checkAngle,if_neg h0,if_neg hn] at h
    have hp : 0 ≤ (s:ℝ) := by exact_mod_cast (le_of_not_gt hn)
    rw [fee,if_neg hn,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (angle_le hx hy hz h) hp

private theorem max_upper (s : ℤ) (h : Inside a b x) :
    (s:ℝ)*(x*2^72) ≤ (maxProd s a b:ℝ) := by
  unfold maxProd
  split
  · push_cast
    exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast (show s ≤ 0 by omega))
  · push_cast
    exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast (show 0 ≤ s by omega))

theorem pay_sound (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (h : checkPay p a b c d e f i j k = true) : bound p x y z := by
  simp only [checkPay,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,hj⟩,hk⟩,hc⟩ := h
  have R := (Int.cast_le (R:=ℝ)).mpr hc
  push_cast at R
  unfold bound
  linarith only [R, fee_upper p.ax hx hy hz hi, fee_upper p.ay hy hx hz hj,
    fee_upper p.az hz hx hy hk, max_upper p.dx hx, max_upper p.dy hy, max_upper p.dz hz]

theorem sound (t : Tree) (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (hg : 0 ≤ shifted h18 x y z) (h : eval t p a b c d e f = true) : bound p x y z := by
  induction t generalizing a b c d e f with
  | empty => exact (bad_sound hx hy hz hg h).elim
  | pay i j k => exact pay_sound (i:=i) (j:=j) (k:=k) hx hy hz h
  | x s t ih jh =>
    simp only [eval,Bool.and_eq_true] at h
    rcases le_total (x*2^72) (((a+b)/2:ℤ):ℝ) with hL|hR
    · exact ih ⟨hx.1,hL⟩ hy hz h.1
    · exact jh ⟨hR,hx.2⟩ hy hz h.2
  | y s t ih jh =>
    simp only [eval,Bool.and_eq_true] at h
    rcases le_total (y*2^72) (((c+d)/2:ℤ):ℝ) with hL|hR
    · exact ih hx ⟨hy.1,hL⟩ hz h.1
    · exact jh hx ⟨hR,hy.2⟩ hz h.2
  | z s t ih jh =>
    simp only [eval,Bool.and_eq_true] at h
    rcases le_total (z*2^72) (((e+f)/2:ℤ):ℝ) with hL|hR
    · exact ih hx hy ⟨hz.1,hL⟩ h.1
    · exact jh hx hy ⟨hR,hz.2⟩ h.2

end Thomson.Graph18.Linear
