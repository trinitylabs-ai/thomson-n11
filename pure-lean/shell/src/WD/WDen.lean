import PAngle
namespace WDen
open Real
noncomputable section
set_option maxHeartbeats 2600000
def numerator (m h : ℝ) := (2*m^2-h^2)^2+4*m^2*(m^2-h^2)
def denominator (m h : ℝ) := 4*m*(2*m^2-h^2)
def estimate (m h : ℝ) := numerator m h / denominator m h

theorem improve {x a : ℝ} (ha : 0 < a) :
    (a^2+x^2)/(2*a) - x = (a-x)^2/(2*a) := by field_simp;ring
theorem approx {m h v : ℝ} (hm : 0 < m)
    (hs : v^2=m^2-h^2) (hv : 0 ≤ v) (hr : h^2 ≤ (48/100)^2*m^2) :
    0 < denominator m h ∧ 0 < v ∧ v ≤ estimate m h ∧
    estimate m h ≤ m ∧ estimate m h - v ≤ 50/1000000*m := by
  have low : (877/1000)*m ≤ v := by
    apply (sq_le_sq₀ (by positivity) hv).mp
    linarith only [hs,hr,sq_nonneg m]
  have hvm : v ≤ m := by apply (sq_le_sq₀ hv hm.le).mp; linarith [sq_nonneg h]
  have vp : 0 < v := by linarith
  have hu : 0 < 2*m^2-h^2 := by linarith [sq_pos_of_pos hm]
  let y := (m^2+v^2)/(2*m)
  have yh : y-v = (m-v)^2/(2*m) := improve hm
  have yl : 0 ≤ y-v := yh.symm ▸ (by positivity : 0 ≤ (m-v)^2/(2*m))
  have yu : y-v ≤ 8/1000*m := by
    rw [yh,div_le_iff₀ (by positivity : 0 < 2*m)]
    have l : (m-v)^2 ≤ (123/1000*m)^2 :=
      (sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith)
    linarith only [l,sq_nonneg m]
  have ym : y ≤ m := by
    unfold y
    rw [div_le_iff₀ (by positivity : 0 < 2*m)]
    linarith [sq_nonneg h]
  have yp : 0 < y := by linarith
  have est : estimate m h = (y^2+v^2)/(2*y) := by
    unfold estimate numerator denominator y
    rw [hs]
    have tu : 0 < m^2+(m^2-h^2) := by linarith
    field_simp
    ring
  have ep : 0 ≤ estimate m h - v := by rw [est,improve yp];positivity
  have em : estimate m h ≤ y := by
    rw [est,div_le_iff₀ (by positivity : 0 < 2*y)]
    nlinarith
  refine ⟨by unfold denominator; positivity,vp,by linarith,em.trans ym,?_⟩
  rw [est,improve yp,div_le_iff₀ (by positivity : 0 < 2*y)]
  have l := (sq_le_sq₀ yl (by positivity : 0 ≤ 8/1000*m)).mpr yu
  have r := mul_le_mul_of_nonneg_left (show 877/1000*m ≤ y by linarith) hm.le
  linarith only [l,r,sq_nonneg m]

def side (ch : Bool) (x : ℝ) := if ch then 2*(1-x) else 1-x^2
def m (ch : Bool) (x y : ℝ) := (side ch x + side ch y)/2
def h (ch : Bool) (x y : ℝ) := (side ch x - side ch y)/2
def bottom (ch : Bool) (x y : ℝ) := if ch then 4*((1-x)*(1-y)) else (1-x^2)*(1-y^2)
def top (ch : Bool) (x y z : ℝ) := if ch then 1+z-x-y else z-x*y
def valid (x : ℝ) := -2251/10000 ≤ x ∧ x ≤ 567/1000
theorem sides {ch : Bool} {x y : ℝ} (hx : valid x) (hy : valid y) :
    0 < side ch x ∧ 13*side ch x ≤ 37*side ch y := by
  unfold valid at hx hy
  cases ch
  · simp only [side, Bool.false_eq_true,if_false]
    have h2 : y^2 ≤ (567/1000:ℝ)^2 := by nlinarith [hy.1,hy.2]
    constructor <;> nlinarith [hx.1,hx.2,sq_nonneg x]
  · simp only [side,if_true]
    constructor <;> linarith [hx.1,hx.2,hy.2]

theorem given {x y : ℝ} (ch : Bool) (hx : valid x) (hy : valid y) :
    let a := m ch x y
    let b := h ch x y
    let v := √(bottom ch x y)
    0 < a ∧ 0 < denominator a b ∧ 0 < v ∧ v ≤ estimate a b ∧
      estimate a b ≤ a ∧ estimate a b - v ≤ 50/1000000*a := by
  obtain ⟨p,r⟩ := sides (ch:=ch) hx hy
  obtain ⟨q,s⟩ := sides (ch:=ch) hy hx
  have hm : 0 < m ch x y := by unfold m; linarith
  have hsq : bottom ch x y = m ch x y ^ 2 - h ch x y ^ 2 := by
    unfold m h bottom side;cases ch <;> simp <;> ring
  have bp : 0 < bottom ch x y := by
    rw [show bottom ch x y = side ch x * side ch y by
      unfold bottom side; cases ch <;> simp <;> ring]
    exact mul_pos p q
  have s0 : -48/100*m ch x y ≤ h ch x y := by unfold m h;linarith
  have s1 : h ch x y ≤ 48/100*m ch x y := by unfold m h; linarith
  refine ⟨hm,approx hm ((Real.sq_sqrt bp.le).trans hsq) (Real.sqrt_nonneg _) ?_⟩
  linarith only [mul_nonneg (sub_nonneg.mpr s0) (sub_nonneg.mpr s1)]
end
end WDen
#print axioms WDen.given
