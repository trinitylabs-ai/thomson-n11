import PWeight
import PAngle
namespace PCode
open Box725 Anchor725
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
def quart (p : ℕ) (x y z : ℝ) : ℝ :=
  (((coef p 0:ℤ):ℝ) / 2^72) +
  (((coef p 1:ℤ):ℝ) / 2^72 * z) +
  (((coef p 2:ℤ):ℝ) / 2^72 * z^2) +
  (((coef p 3:ℤ):ℝ) / 2^72 * z^3) +
  (((coef p 4:ℤ):ℝ) / 2^72 * z^4) +
  (((coef p 5:ℤ):ℝ) / 2^72 * y) +
  (((coef p 6:ℤ):ℝ) / 2^72 * y * z) +
  (((coef p 7:ℤ):ℝ) / 2^72 * y * z^2) +
  (((coef p 8:ℤ):ℝ) / 2^72 * y * z^3) +
  (((coef p 9:ℤ):ℝ) / 2^72 * y^2) +
  (((coef p 10:ℤ):ℝ) / 2^72 * y^2 * z) +
  (((coef p 11:ℤ):ℝ) / 2^72 * y^2 * z^2) +
  (((coef p 12:ℤ):ℝ) / 2^72 * y^3) +
  (((coef p 13:ℤ):ℝ) / 2^72 * y^3 * z) +
  (((coef p 14:ℤ):ℝ) / 2^72 * y^4) +
  (((coef p 15:ℤ):ℝ) / 2^72 * x) +
  (((coef p 16:ℤ):ℝ) / 2^72 * x * z) +
  (((coef p 17:ℤ):ℝ) / 2^72 * x * z^2) +
  (((coef p 18:ℤ):ℝ) / 2^72 * x * z^3) +
  (((coef p 19:ℤ):ℝ) / 2^72 * x * y) +
  (((coef p 20:ℤ):ℝ) / 2^72 * x * y * z) +
  (((coef p 21:ℤ):ℝ) / 2^72 * x * y * z^2) +
  (((coef p 22:ℤ):ℝ) / 2^72 * x * y^2) +
  (((coef p 23:ℤ):ℝ) / 2^72 * x * y^2 * z) +
  (((coef p 24:ℤ):ℝ) / 2^72 * x * y^3) +
  (((coef p 25:ℤ):ℝ) / 2^72 * x^2) +
  (((coef p 26:ℤ):ℝ) / 2^72 * x^2 * z) +
  (((coef p 27:ℤ):ℝ) / 2^72 * x^2 * z^2) +
  (((coef p 28:ℤ):ℝ) / 2^72 * x^2 * y) +
  (((coef p 29:ℤ):ℝ) / 2^72 * x^2 * y * z) +
  (((coef p 30:ℤ):ℝ) / 2^72 * x^2 * y^2) +
  (((coef p 31:ℤ):ℝ) / 2^72 * x^3) +
  (((coef p 32:ℤ):ℝ) / 2^72 * x^3 * z) +
  (((coef p 33:ℤ):ℝ) / 2^72 * x^3 * y) +
  (((coef p 34:ℤ):ℝ) / 2^72 * x^4)

variable {i j k : ℝ} {X Y Z A B C D V : E}
variable {x y z a b c d v : ℝ}
theorem ev_pow (t : E) (n : ℕ) : ev i j k (pow t n) = ev i j k t ^ n := by
  induction n with
  | zero => simp [pow,ev]
  | succ n ih => rw [pow,ev,ih,pow_succ]
theorem ev_sub (r s : E) : ev i j k (sub r s) = ev i j k r - ev i j k s := by
  simp [sub, ev, sub_eq_add_neg]

theorem evalPack (p : ℕ)
    (hA : ev i j k A = a) (hB : ev i j k B = b) (hC : ev i j k C = c)
    (hX : ev i j k X = 262144*x*a) (hY : ev i j k Y = 262144*y*b)
    (hZ : ev i j k Z = 262144*z*c) :
    ev i j k (pack p X Y Z A B C) = quart p x y z * (262144^8*(a*b*c)^4) := by
  simp only [pack, t, ev, ev_pow, hA,hB,hC,hX,hY,hZ,quart, Int.cast_mul, Int.cast_pow, q]
  norm_num
  ring

theorem evalDen
    (hA : ev i j k A = a) (hB : ev i j k B = b) (hC : ev i j k C = c) :
    ev i j k (denom A B C) = 262144^8*(a*b*c)^4 := by
  simp only [denom,mul3,ev,ev_pow,hA,hB,hC,q]
  norm_num

theorem evalCubic (hd : ev i j k D = d) (hv : ev i j k V = v*d) :
    ev i j k (cubic V D) = 6000000*(1000000*d)^3*PAngle.cubic v := by
  simp only [cubic, mul3, ev, ev_sub, ev_pow, hd, hv, PAngle.cubic]
  norm_num
  ring

theorem evalBase
    (hA : ev i j k A = a) (hB : ev i j k B = b)
    (hX : ev i j k X = 262144*x*a) (hY : ev i j k Y = 262144*y*b) :
    ev i j k (base X Y A B) = 2500*262144^2*a^2*b^2*PAngle.low x y := by
  simp only [base, mul3, ev, ev_sub, ev_pow,hA,hB,hX,hY,PAngle.low,q]
  norm_num
  ring

theorem evalPay
    (hA : ev i j k A = a) (hB : ev i j k B = b) (hC : ev i j k C = c)
    (hX : ev i j k X = 262144*x*a) (hY : ev i j k Y = 262144*y*b)
    (hZ : ev i j k Z = 262144*z*c)
    (hd : ev i j k D = d) (hv : ev i j k V = v*d) :
    ev i j k (pay X Y Z A B C D V) =
      15000000000*(1000000*d)^3*262144^2*a^2*b^2*c *
        (PAngle.cubic v*PAngle.low x y-(z-x*y)) := by
  simp only [pay,mul3,ev,ev_sub,ev_pow,evalCubic hd hv,evalBase hA hB hX hY,
    hX,hY,hZ,hA,hB,hC,hd,q]
  norm_num
  ring

theorem angle {p : ℕ} (h : model p X Y Z A B C = true)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : ev i j k A = a) (hB : ev i j k B = b) (hC : ev i j k C = c)
    (hX : ev i j k X = 262144*x*a) (hY : ev i j k Y = 262144*y*b)
    (hZ : ev i j k Z = 262144*z*c)
    (x2 : x^2 ≤ 54/1000) (y2 : y^2 ≤ 54/1000) :
    quart p x y z ≤ Real.arccos ((z-x*y)/√((1-x^2)*(1-y^2))) := by
  simp only [model,Bool.and_eq_true] at h
  obtain ⟨⟨hu,hw⟩,hr⟩ := h
  have p0 := pay_all hu i j k hi hj hk
  have p1 := pay_all hw i j k hi hj hk
  have s := pay_all hr i j k hi hj hk
  have hd := evalDen hA hB hC
  have hv := evalPack p hA hB hC hX hY hZ
  rw [evalPay hA hB hC hX hY hZ hd hv] at s
  simp only [ev_sub, ev, hd, hv] at p0 p1
  norm_num at p0 p1
  have dd : (0:ℝ) < 262144^8 * (a*b*c)^4 := by positivity
  refine PAngle.finish ?_ ?_ x2 y2 ?_
  · apply le_of_mul_le_mul_right _ dd
    norm_num
    linarith only [p0]
  · apply le_of_mul_le_mul_right _ dd
    norm_num
    linarith only [p1]
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right s (by positivity))

def param (s : I) (r : ℝ) := (r*262144 - s.l) / ((s.h:ℝ)+1-r*262144)
theorem param_nonneg {s : I} {r : ℝ} (lo : s.l ≤ r*262144) (up : r*262144 ≤ s.h) :
    0 ≤ param s r := div_nonneg (sub_nonneg.mpr lo) (by linarith)
theorem lin_ok (s : I) (r : ℝ) (w : E) (e : ev i j k w = param s r) (u : r*262144 ≤ s.h) :
    ev i j k (lin s w) = 262144*r*(1 + param s r) := by
  have m : (0:ℝ) < s.h + 1-r*262144 := by linarith
  simp only [lin,ev,e,param,Int.cast_add,Int.cast_one]
  field_simp
  ring

theorem sound {p : ℕ} {box : Box725.B} (hc : check p box = true)
    (xl : box.x.l ≤ x*262144) (xu : x*262144 ≤ box.x.h)
    (yl : box.y.l ≤ y*262144) (yu : y*262144 ≤ box.y.h)
    (zl : box.z.l ≤ z*262144) (zu : z*262144 ≤ box.z.h)
    (x2 : x^2 ≤ 54/1000) (y2 : y^2 ≤ 54/1000) :
    quart p x y z ≤ Real.arccos ((z-x*y)/√((1-x^2)*(1-y^2))) := by
  have hi := param_nonneg xl xu
  have hj := param_nonneg yl yu
  have hk := param_nonneg zl zu
  unfold check at hc
  refine angle hc hi hj hk (a:=1 + param box.x x) (b:=1 + param box.y y)
    (c:=1 + param box.z z) (by positivity) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ x2 y2
  · simp [one,ev]
  · simp [one,ev]
  · simp [one,ev]
  · exact lin_ok _ _ _ rfl xu
  · exact lin_ok _ _ _ rfl yu
  · exact lin_ok _ _ _ rfl zu
end
end PCode
#print axioms PCode.sound
