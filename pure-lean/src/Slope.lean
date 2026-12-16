import Fix
import FacePriceMVT
import LinearFace
namespace Thomson.Graph18.Fixed
open FaceMVT Real
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def sq (p : I) := mul p p
def unit (p : I) := sub (nt 1) (sq p)
def det (x y z : I) := sub (sub (sub (add (nt 1) (mul (mul (mul (nt 2) x) y) z)) (sq x)) (sq y)) (sq z)
def shift (h x y z : I) :=
  let o := sub (nt 1) h
  let a := sub x h
  let b := sub y h
  let c := sub z h
  sub (add (mul (sq o) o) (mul (nt 2) (mul (mul a b) c)))
      (mul o (add (add (sq a) (sq b)) (sq c)))
def denom (x y z : I) := mul (unit x) (root (det x y z))
def slope (A B C U m : ℤ) (h x y z : I) :=
  let n := add (add (mul (nt (-A)) (unit x)) (mul (nt B) (sub z (mul x y)))) (mul (nt C) (sub y (mul x z)))
  add (add (nt U) (mul n (inv (denom x y z))))
      (mul (nt m) (mul (nt 2) (add (mul (sub y h) (sub z h)) (mul (sub (nt 1) h) (sub h x)))))
def ready (x y z : I) : Prop := 0 < (unit x).a ∧ 0 < (det x y z).a ∧ 0 < (denom x y z).a
instance (x y z : I) : Decidable (ready x y z) := by unfold ready; infer_instance
variable {x y z h : ℝ} {X Y Z H : I}
theorem sq_ok (hx : X.ok x) : (sq X).ok (x^2) := by rw [sq,pow_two]; exact mul_ok hx hx
theorem one_ok : (nt 1).ok 1 := by simpa using nt_ok 1
theorem two_ok : (nt 2).ok 2 := by simpa using nt_ok 2
theorem unit_ok (hx : X.ok x) : (unit X).ok (1-x^2) := sub_ok one_ok (sq_ok hx)
theorem det_ok (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) : (det X Y Z).ok (gram x y z) :=
  sub_ok (sub_ok (sub_ok (add_ok one_ok (mul_ok (mul_ok (mul_ok two_ok hx) hy) hz)) (sq_ok hx)) (sq_ok hy)) (sq_ok hz)
theorem shift_ok (hh : H.ok h) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) :
    (shift H X Y Z).ok (shifted h x y z) := by
  have o := sub_ok one_ok hh
  have a := sub_ok hx hh
  have b := sub_ok hy hh
  have c := sub_ok hz hh
  rw [show shifted h x y z = ((1-h)^2*(1-h)+2*((x-h)*(y-h)*(z-h))) -
    (1-h)*(((x-h)^2+(y-h)^2)+(z-h)^2) by unfold shifted; ring]
  exact sub_ok (add_ok (mul_ok (sq_ok o) o) (mul_ok two_ok (mul_ok (mul_ok a b) c)))
    (mul_ok o (add_ok (add_ok (sq_ok a) (sq_ok b)) (sq_ok c)))

theorem slope_ok (A B C U m : ℤ) (hh : H.ok h) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (hr : ready X Y Z) :
    (slope A B C U m H X Y Z).ok (slopeX A B C U h m x y z) := by
  have n := add_ok (add_ok (mul_ok (nt_ok (-A)) (unit_ok hx)) (mul_ok (nt_ok B) (sub_ok hz (mul_ok hx hy))))
    (mul_ok (nt_ok C) (sub_ok hy (mul_ok hx hz)))
  rw [Int.cast_neg] at n
  have d := mul_ok (unit_ok hx) (root_ok (det_ok hx hy hz) hr.2.1)
  rw [slopeX,div_eq_mul_inv]
  exact add_ok (add_ok (nt_ok U) (mul_ok n (inv_ok d hr.2.2)))
    (mul_ok (nt_ok m) (mul_ok two_ok (add_ok (mul_ok (sub_ok hy hh) (sub_ok hz hh))
      (mul_ok (sub_ok one_ok hh) (sub_ok hh hx)))))

def QPt (k : ℤ) : I := ⟨k,k⟩
noncomputable def atQ (k : ℤ) := (k:ℝ)/2^72
theorem pt_ok (k : ℤ) : (QPt k).ok (atQ k) := by
  simp [I.ok,Inside,QPt,atQ]
theorem base_ok {k : ℤ} (h : X.a ≤ k ∧ k ≤ X.b) : X.ok (atQ k) := by
  simp [I.ok,Inside,atQ]
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
theorem segment {x0 t : ℝ} (h0 : X.ok x0) (hx : X.ok x) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    X.ok (path x0 x t) := by
  unfold I.ok Inside path at *
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h0.1 ht',mul_le_mul_of_nonneg_left hx.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left h0.2 ht',mul_le_mul_of_nonneg_left hx.2 ht.1]
theorem lower {p : I} (h : p.ok x) : atQ p.a ≤ x := by
  exact (div_le_iff₀ (by positivity : (0:ℝ)<2^72)).mpr h.1

def base (a : ℤ) (k : ℕ) := fract (max 0 a*321699 - |a| *(k:ℤ)*100) 102400
theorem base_lower {a : ℤ} {k : ℕ} (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (h : Linear.checkAngle (-a) X.a X.b Y.a Y.b Z.a Z.b k = true) :
    atQ (base a k).a ≤ a*θ x y z := by
  have hb := lower (frac_ok (a := max 0 a*321699 - |a| *(k:ℤ)*100) (b := 102400) (by decide))
  apply hb.trans
  have hu := Linear.fee_upper (-a) hx hy hz h
  have hpi : (321699:ℝ)/102400 ≤ π := by linarith only [Real.pi_gt_d6]
  by_cases ha : 0 < a
  · rw [max_eq_right ha.le,abs_of_pos ha]
    have har : (0:ℝ) < a := by exact_mod_cast ha
    simp only [Linear.fee, if_pos (neg_neg_of_pos ha),Int.cast_neg,neg_neg,abs_neg,abs_of_pos har] at hu
    push_cast
    linarith only [hu,mul_le_mul_of_nonneg_left hpi har.le]
  · have han := le_of_not_gt ha
    have har : (a:ℝ) ≤ 0 := by exact_mod_cast han
    rw [max_eq_left han,abs_of_nonpos han]
    simp only [Linear.fee, if_neg (not_lt.mpr (neg_nonneg.mpr han)),Int.cast_neg,abs_neg,abs_of_nonpos har] at hu
    push_cast
    linarith only [hu]
end Thomson.Graph18.Fixed
