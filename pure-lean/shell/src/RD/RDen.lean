import WDen
namespace RDen
open WDen Real
noncomputable section
set_option maxHeartbeats 2400000
def aux (m h : ℝ) := 1176*m^2-625*h^2
def numerator (m h : ℝ) := (aux m h)^2+1175^2*m^2*(m^2-h^2)
def denominator (m h : ℝ) := 2350*m*aux m h
def estimate (m h : ℝ) := numerator m h / denominator m h
theorem approx {m h v : ℝ} (hm : 0 < m)
    (hs : v^2=m^2-h^2) (hv : 0 ≤ v) (hr : h^2 ≤ (48/100)^2*m^2) :
    0 < RDen.denominator m h ∧ 0 < v ∧ v ≤ RDen.estimate m h ∧
    RDen.estimate m h - v ≤ 1/1000000*m := by
  have low : (877/1000)*m ≤ v := by
    apply (sq_le_sq₀ (by positivity) hv).mp
    linarith only [hs,hr,sq_nonneg m]
  have high : v ≤ m := by apply (sq_le_sq₀ hv hm.le).mp; linarith [sq_nonneg h]
  have vp : 0 < v := by linarith
  let y := aux m h / (1175*m)
  have he : aux m h - v*(1175*m) = 625*(v-47/50*m)^2 - 5/4*m^2 := by
    unfold aux
    linarith only [hs]
  have hd : 0 < 1175*m := by positivity
  have hy1 : -(11/10000*m) ≤ y-v := by
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith only [he,sq_nonneg (v-47/50*m),sq_nonneg m]
  have hy2 : y-v ≤ 11/10000*m := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    have hs2 : (v-47/50*m)^2 ≤ (63/1000*m)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ v-877/1000*m by linarith)
        (show 0 ≤ 1003/1000*m-v by linarith)]
    linarith only [he,hs2,sq_nonneg m]
  have yl : 87/100*m ≤ y := by linarith
  have hp : 0 < y := by linarith
  have hu : 0 < aux m h := by simpa using (lt_div_iff₀ hd).mp hp
  have est : RDen.estimate m h = (y^2+v^2)/(2*y) := by
    unfold RDen.estimate RDen.numerator RDen.denominator y
    rw [hs]
    field_simp
    <;> ring
  have diff : RDen.estimate m h - v = (y-v)^2/(2*y) := by rw [est,WDen.improve hp]
  refine ⟨by unfold RDen.denominator; positivity,vp,sub_nonneg.mp (by rw [diff];positivity),?_⟩
  rw [diff,div_le_iff₀ (by positivity : 0 < 2*y)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr hy1),
    mul_le_mul_of_nonneg_right yl hm.le, sq_nonneg m]
theorem given {x y : ℝ} (ch : Bool) (hx : valid x) (hy : valid y) :
    let a := m ch x y
    let b := h ch x y
    let v := √(bottom ch x y)
    0 < a ∧ 0 < denominator a b ∧ 0 < v ∧ v ≤ estimate a b ∧
      estimate a b - v ≤ 1/1000000*a := by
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
end RDen
#print axioms RDen.given
