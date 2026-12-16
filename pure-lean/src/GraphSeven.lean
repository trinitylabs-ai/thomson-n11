import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Deg78.Angle78
import familyA.PhysicalThree
import census_bridge.RegisteredCell
import PhysicalRootHandoff

/- Source: Ang18Int.lean -/

/-! Outward cosine enclosures. Use the 43 halvings only in the initial scale.
All subsequent multiplications and divisions are integer arithmetic. -/
namespace Thomson.Graph18
namespace AngInt

def S : Int := 2^212

def seed (k : Nat) : Int := S - (k : Int)^2 * 2^105

def lower (k : Nat) : Nat → Int
  | 0 => seed k
  | n+1 => (2 * (max 0 (lower k n))^2) / S - S

def upper (k : Nat) : Nat → Int
  | 0 => seed k + (k : Int)^4
  | n+1 => -((-(2 * (upper k n)^2)) / S) - S

end AngInt

def cosLo (k : Nat) : Int := AngInt.lower k 43 / 2^140
def cosHi (k : Nat) : Int := -((-AngInt.upper k 43) / 2^140)
end Thomson.Graph18

/- Source: Ang18.lean -/

/-! Q72 cosine and angle comparisons with integer witnesses. The initial
angle k / 2^53 has a fourth-order error of at most k^4 / 2^212. Each
doubling starts on [0,π/2], including the one producing a negative cosine. -/
namespace Thomson.Graph18
open Real
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

namespace AngInt

theorem positiveS : (0:ℝ) < S := by norm_num [S]

theorem floor_mul (m : ℤ) {d : ℤ} (hd : d ≠ 0) :
    ((m / d : ℤ):ℝ) * d ≤ m := by
  have h : ((m / d * d : ℤ):ℝ) ≤ m := by exact_mod_cast Int.ediv_mul_le m hd
  rwa [Int.cast_mul] at h

theorem ceil_mul (m : ℤ) {d : ℤ} (hd : d ≠ 0) :
    (m:ℝ) ≤ ((-((-m) / d) : ℤ):ℝ) * d := by
  have h := floor_mul (-m) hd
  rw [Int.cast_neg] at h
  rw [Int.cast_neg, neg_mul]
  exact le_neg.mp h

theorem start_bounds {k : ℕ} (hk : k ≤ 3216) :
    (seed k : ℝ) ≤ cos ((k:ℝ) / 2^53) * S ∧
    cos ((k:ℝ) / 2^53) * S ≤ (seed k : ℝ) + (k:ℝ)^4 := by
  let x := (k:ℝ) / 2^53
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : |x| ≤ 1 := by
    have hb : (k:ℝ) ≤ 3216 := by exact_mod_cast hk
    rw [abs_of_nonneg hx]
    unfold x
    linarith only [hb]
  have hu := (abs_le.mp (Real.cos_bound hx1)).2
  rw [abs_of_nonneg hx] at hu
  have htop : cos x ≤ 1 - x^2/2 + x^4 := by
    linarith only [hu,pow_nonneg hx 4]
  have he : (seed k:ℝ) = (1-x^2/2)*S := by
    unfold seed x S
    push_cast
    ring
  have h4 : x^4 * S = (k:ℝ)^4 := by
    unfold x S
    push_cast
    ring
  rw [he,← h4,← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right Real.one_sub_sq_div_two_le_cos positiveS.le,
    mul_le_mul_of_nonneg_right htop positiveS.le⟩

theorem step {x : ℝ} {l u : ℤ} (hc : 0 ≤ cos x)
    (hl : (l:ℝ) ≤ cos x * S) (hu : cos x * S ≤ (u:ℝ)) :
    (((2*(max 0 l)^2)/S-S : ℤ):ℝ) ≤ cos (2*x) * S ∧
    cos (2*x) * S ≤ ((-((-(2*u^2))/S)-S : ℤ):ℝ) := by
  have h0 := mul_nonneg hc positiveS.le
  have hm : ((max 0 l:ℤ):ℝ) ≤ cos x * S := by
    rcases le_total 0 l with h|h
    · rw [max_eq_right h]; exact hl
    · rw [max_eq_left h, Int.cast_zero]; exact h0
  have hm0 : (0:ℝ) ≤ ((max 0 l:ℤ):ℝ) := by exact_mod_cast (le_max_left (0:ℤ) l)
  have hlow := pow_le_pow_left₀ hm0 hm 2
  have hupp := pow_le_pow_left₀ h0 hu 2
  have hf := floor_mul (2*(max 0 l)^2) (show S ≠ 0 by norm_num [S])
  have hg := ceil_mul (2*u^2) (show S ≠ 0 by norm_num [S])
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hf hg
  rw [Real.cos_two_mul, Int.cast_sub, Int.cast_sub]
  constructor
  · apply le_of_mul_le_mul_right _ positiveS
    linarith only [hf,hlow]
  · apply le_of_mul_le_mul_right _ positiveS
    linarith only [hg,hupp]

theorem rad_le {k : ℕ} (hk : k ≤ 3216) : (k:ℝ) / 1024 ≤ π := by
  have hb : (k:ℝ) ≤ 3216 := by exact_mod_cast hk
  linarith only [hb,Real.pi_gt_d4]

theorem scaled {k : ℕ} (hk : k ≤ 3216) (n : ℕ) (hn : n ≤ 43) :
    (lower k n:ℝ) ≤ cos ((k:ℝ) / 2^53 * 2^n) * S ∧
    cos ((k:ℝ) / 2^53 * 2^n) * S ≤ (upper k n:ℝ) := by
  induction n with
  | zero =>
    simpa only [lower,upper,pow_zero,mul_one,Int.cast_add,Int.cast_pow,Int.cast_natCast]
      using start_bounds hk
  | succ n ih =>
    have hi := ih (Nat.le_of_succ_le hn)
    have hpow : (2:ℝ)^n ≤ 2^42 :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le_succ hn)
    have harg : (k:ℝ) / 2^53 * 2^n ≤ π/2 := by
      have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (k:ℝ) / 2^53 by positivity)
      linarith only [hh,rad_le hk]
    have hneg : -(π/2) ≤ (k:ℝ) / 2^53 * 2^n :=
      (neg_nonpos.mpr (by positivity)).trans (by positivity)
    rw [lower,upper,show (k:ℝ)/2^53 * 2^(n+1) = 2*((k:ℝ)/2^53 * 2^n) by ring]
    exact step (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hneg harg) hi.1 hi.2

end AngInt

open AngInt

theorem cos_bounds {k : ℕ} (hk : k ≤ 3216) :
    (cosLo k : ℝ) / 2^72 ≤ cos ((k:ℝ)/1024) ∧ cos ((k:ℝ)/1024) ≤ (cosHi k:ℝ) / 2^72 := by
  have hs := scaled hk 43 (le_refl _)
  rw [show (k:ℝ)/2^53 * 2^43 = (k:ℝ)/1024 by ring] at hs
  have hl := (floor_mul (lower k 43) (show (2:ℤ)^140 ≠ 0 by norm_num)).trans hs.1
  have hu := hs.2.trans (ceil_mul (upper k 43) (show (2:ℤ)^140 ≠ 0 by norm_num))
  rw [← cosLo] at hl
  rw [← cosHi] at hu
  simp only [S,Int.cast_pow,Int.cast_ofNat] at hl hu
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
    linarith only [hl]
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
    linarith only [hu]

theorem angle_lower {k : ℕ} (hk : k ≤ 3216) {z : ℝ} (h : z ≤ (cosLo k:ℝ) / 2^72) :
    (k:ℝ)/1024 ≤ Real.arccos z := by
  have hh := Real.arccos_le_arccos (h.trans (cos_bounds hk).1)
  rwa [Real.arccos_cos (x := (k:ℝ)/1024) (by positivity) (rad_le hk)] at hh

theorem angle_upper {k : ℕ} (hk : k ≤ 3216) {z : ℝ} (h : (cosHi k:ℝ) / 2^72 ≤ z) :
    Real.arccos z ≤ (k:ℝ)/1024 := by
  have hh := Real.arccos_le_arccos ((cos_bounds hk).2.trans h)
  rwa [Real.arccos_cos (x := (k:ℝ)/1024) (by positivity) (rad_le hk)] at hh

end Thomson.Graph18

#print axioms Thomson.Graph18.cos_bounds
#print axioms Thomson.Graph18.angle_lower
#print axioms Thomson.Graph18.angle_upper

/- Source: Acos18Int.lean -/

namespace Thomson.Graph18

def aok (n ld ud : Int) (k : Nat) : Bool :=
  decide (k ≤ 3216) &&
    (let c := cosHi k
     if 0 ≤ c then decide (0 ≤ n ∧ c^2 * ud ≤ n^2 * (2^72)^2)
     else decide (0 ≤ n ∨ n^2 * (2^72)^2 ≤ c^2 * ld))

end Thomson.Graph18

/- Source: Acos18.lean -/

namespace Thomson.Graph18
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

/-- For a nonnegative cosine, the upper denominator bound gives the
larger required numerator. For a negative cosine the lower bound does.
The actual denominator must be positive. -/
private theorem scaled_compare {n l u c q t d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hn : n ≤ t*q^2) (hl : l ≤ d^2*q^4) (hu : d^2*q^4 ≤ u)
    (hp : 0 ≤ c → 0 ≤ n ∧ c^2*u ≤ n^2*q^2)
    (hm : c < 0 → 0 ≤ n ∨ n^2*q^2 ≤ c^2*l) :
    c / q ≤ t / d := by
  apply (div_le_div_iff₀ hq hd).mpr
  apply le_of_mul_le_mul_right _ hq
  rw [mul_assoc t, ← sq]
  refine le_trans ?_ hn
  apply le_of_mul_le_mul_right _ hq
  by_cases hc : 0 ≤ c
  · obtain ⟨h0,h1⟩ := hp hc
    refine le_of_sq_le_sq ?_ (mul_nonneg h0 hq.le)
    calc
      (c*d*q*q)^2 = c^2 * (d^2*q^4) := by ring
      _ ≤ c^2*u := mul_le_mul_of_nonneg_left hu (sq_nonneg c)
      _ ≤ n^2*q^2 := h1
      _ = (n*q)^2 := by ring
  · have hc' := lt_of_not_ge hc
    have hc0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc'.le hd.le) hq.le) hq.le
    rcases hm hc' with h0 | h1
    · exact hc0.trans (mul_nonneg h0 hq.le)
    · apply neg_le_neg_iff.mp
      refine le_of_sq_le_sq ?_ (neg_nonneg.mpr hc0)
      calc
        (-(n*q))^2 = n^2*q^2 := by ring
        _ ≤ c^2*l := h1
        _ ≤ c^2 * (d^2*q^4) := mul_le_mul_of_nonneg_left hl (sq_nonneg c)
        _ = (-(c*d*q*q))^2 := by ring

theorem aok_sound {n ld ud : Int} {k : Nat} {t d : ℝ}
    (check : aok n ld ud k = true) (hd : 0 < d)
    (hn : (n:ℝ) ≤ t * (2^72)^2) (hl : (ld:ℝ) ≤ d^2 * (2^72)^4)
    (hu : d^2 * (2^72)^4 ≤ (ud:ℝ)) :
    Real.arccos (t / d) ≤ (k:ℝ)/1024 := by
  simp only [aok, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨hk,hc⟩ := check
  apply angle_upper hk
  refine scaled_compare (by positivity) hd hn hl hu ?_ ?_
  · intro h
    have hi : 0 ≤ cosHi k := by exact_mod_cast h
    simp only [if_pos hi,decide_eq_true_eq] at hc
    exact_mod_cast hc
  · intro h
    have hi : cosHi k < 0 := by exact_mod_cast h
    simp only [if_neg (not_le_of_gt hi),decide_eq_true_eq] at hc
    exact_mod_cast hc

end Thomson.Graph18
#print axioms Thomson.Graph18.aok_sound

/- Source: Face18.lean -/

/-! Gram inequalities used in the 18-face propagation trace.
All three corners are selected independently. No ordering of the archived
face is imposed, and no division by its area or by a side length is used. -/
namespace Thomson.Graph18
open DelaunayHandoff ThreePhysicalGraphs

noncomputable def h18 : ℝ := (6222/10000)^2

noncomputable def shifted (h x y z : ℝ) : ℝ :=
  (1-h)*(1+2*x*y*z-x^2-y^2-z^2)-2*h*(1-x)*(1-y)*(1-z)

theorem gram_bounds {p : Configuration 11} (hs : OnUnitSphere p) (i j k : Fin 11) :
    0 ≤ shifted 0 (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) := by
  have g := Frame3D.gram_nonneg (p i) (p j) (p k)
    (Sectors.unit_dot hs i) (Sectors.unit_dot hs j) (Sectors.unit_dot hs k)
  unfold shifted
  linear_combination g

/-- Interpolate the unshifted Gram determinant and the zero determinant
of the projections to the supporting plane. -/
theorem shift_between {x y z s h : ℝ}
    (g : 0 ≤ shifted 0 x y z) (hs : 0 < s) (hh : h ≤ s^2)
    (e : ((1-x^2)*(1-y^2)-(z-x*y)^2)*(1-s^2) = 2*s^2*(1-x)*(1-y)*(1-z)) :
    0 ≤ shifted h x y z := by
  have he : s^2 * shifted h x y z = (s^2-h) * shifted 0 x y z := by
    unfold shifted
    linear_combination h * e
  apply nonneg_of_mul_nonneg_right _ (pow_pos hs 2)
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hh) g

theorem face_bounds {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {f : Face} (hf : f ∈ fs) {i j k : Fin 11}
    (hi : i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) (hj : j=f.1 ∨ j=f.2.1 ∨ j=f.2.2)
    (hk : k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) :
    2*h18-1 ≤ dot (p i) (p j) ∧
    0 ≤ shifted h18 (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) := by
  obtain ⟨hs,_,supp,_,_,_,r,hr,hR⟩ := hp
  obtain ⟨n,hn,_,hb,hc,hu⟩ := supp f hf
  have plane (m : Fin 11) (hm : m=f.1 ∨ m=f.2.1 ∨ m=f.2.2) :
      dot n (p m) = dot n (p f.1) := by
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact hb
    · exact hc
  have hcos : (6222/10000 : ℝ) ≤ Real.cos (r * Real.pi / 180) := by
    rcases hR.eq_or_lt with rfl | h
    · exact Degree9Const.cos_lb_radius
    · exact Degree9Const.cos_radius_ge hr.1 h
  have ht : (6222/10000 : ℝ) ≤ dot n (p i) := by
    rw [plane i hi]
    exact hcos.trans (DegreeHigh.height_ge hr hn hu)
  have hs0 : 0 < dot n (p i) := lt_of_lt_of_le (by norm_num) ht
  have hs2 : h18 ≤ dot n (p i)^2 := pow_le_pow_left₀ (by norm_num) ht 2
  have hj' := (plane j hj).trans (plane i hi).symm
  have hk' := (plane k hk).trans (plane i hi).symm
  constructor
  · have hpair := DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hj'
    linarith only [hpair,hs2]
  · exact shift_between (gram_bounds hs i j k) hs0 hs2
      (Frame3D.gram_height (p i) (p j) (p k) n (Sectors.unit_dot hs i)
        (Sectors.unit_dot hs j) (Sectors.unit_dot hs k) hn hj' hk')

end Thomson.Graph18
#print axioms Thomson.Graph18.gram_bounds
#print axioms Thomson.Graph18.shift_between
#print axioms Thomson.Graph18.face_bounds

/- Source: Box18.lean -/

/-! Integer rejection of a closed Q72 box on three face dots.
Shift each dot by the common height squared and clear the denominator.
The product term has its maximum at a corner. Each subtracted square
is bounded below by the squared distance of its interval from zero. -/
namespace Thomson.Graph18
namespace Box18

def off (a : ℤ) : ℤ := 100000000 * a - 6222^2 * 2^72

def cap : ℤ := (100000000 - 6222^2) * 2^72

def near (a b : ℤ) : ℤ := max 0 (max a (-b))

def prodHi (a b c d e f : ℤ) : ℤ :=
  max (max (max (a*c*e) (a*c*f)) (max (a*d*e) (a*d*f)))
      (max (max (b*c*e) (b*c*f)) (max (b*d*e) (b*d*f)))

private theorem endBound {x a b : ℝ} (h : a ≤ x ∧ x ≤ b) (u : ℝ) :
    u*x ≤ max (u*a) (u*b) := by
  rcases le_total 0 u with hp | hn
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hp)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hn)

private theorem middleBound {x a b : ℝ} (h : a ≤ x ∧ x ≤ b) (u v : ℝ) :
    u*x*v ≤ max (u*a*v) (u*b*v) := by
  rw [mul_right_comm u x v, mul_right_comm u a v, mul_right_comm u b v]
  exact endBound h (u*v)

theorem prodBound {a b c d e f : ℤ} {x y z : ℝ}
    (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d)
    (hz : (e : ℝ) ≤ z ∧ z ≤ f) :
    x*y*z ≤ (prodHi a b c d e f : ℝ) := by
  unfold prodHi
  push_cast
  have yz (u : ℝ) := (middleBound hy u z).trans
    (max_le_max (endBound hz (u*c)) (endBound hz (u*d)))
  have first := middleBound hx y z
  rw [mul_comm y x, mul_comm y (a : ℝ), mul_comm y (b : ℝ)] at first
  exact first.trans (max_le_max (yz a) (yz b))

theorem sqBound {a b : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x ∧ x ≤ b) :
    (near a b : ℝ)^2 ≤ x^2 := by
  unfold near
  push_cast
  have hm : max 0 (max (a : ℝ) (-(b : ℝ))) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
      ((neg_le_neg h.2).trans (neg_le_abs _)))
  simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hm 2

noncomputable def scale (x : ℝ) : ℝ := 100000000 * (x * 2^72) - 6222^2 * 2^72

theorem scaleBound {a b : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x * 2^72 ∧ x * 2^72 ≤ b) :
    (off a : ℝ) ≤ scale x ∧ scale x ≤ off b := by
  unfold scale off
  push_cast
  exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left h.1 (by norm_num)) (by norm_num),
         sub_le_sub (mul_le_mul_of_nonneg_left h.2 (by norm_num)) (by norm_num)⟩

theorem scaleGram {x y z : ℝ} (h : 0 ≤ shifted h18 x y z) :
    (cap : ℝ) * (scale x ^ 2 + scale y ^ 2 + scale z ^ 2) ≤
      (cap : ℝ)^3 + 2 * (scale x * scale y * scale z) := by
  apply sub_nonneg.mp
  have e : (cap : ℝ)^3 + 2 * (scale x * scale y * scale z) -
      (cap : ℝ) * (scale x ^ 2 + scale y ^ 2 + scale z ^ 2) =
      (100000000 * 2^72)^3 * shifted h18 x y z := by
    unfold scale cap shifted h18
    push_cast
    ring
  rw [e]
  exact mul_nonneg (by positivity) h

theorem accept {a b c d e f : ℤ} {x y z : ℝ}
    (hx : (a : ℝ) ≤ scale x ∧ scale x ≤ b)
    (hy : (c : ℝ) ≤ scale y ∧ scale y ≤ d)
    (hz : (e : ℝ) ≤ scale z ∧ scale z ≤ f)
    (h : 0 ≤ shifted h18 x y z) :
    cap * (near a b ^ 2 + near c d ^ 2 + near e f ^ 2) ≤
      cap^3 + 2 * prodHi a b c d e f := by
  have hcap : 0 ≤ (cap : ℝ) := by norm_num [cap]
  have hl := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (sqBound hx) (sqBound hy)) (sqBound hz)) hcap
  have hu := add_le_add_right
    (mul_le_mul_of_nonneg_left (prodBound hx hy hz) (by norm_num : (0 : ℝ) ≤ 2))
    ((cap : ℝ)^3)
  exact_mod_cast hl.trans ((scaleGram h).trans hu)

end Box18
open Box18

def bad (l1 u1 l2 u2 l3 u3 : ℤ) : Bool :=
  let a := off l1
  let b := off u1
  let c := off l2
  let d := off u2
  let e := off l3
  let f := off u3
  decide (cap^3 + 2 * prodHi a b c d e f <
    cap * (near a b ^ 2 + near c d ^ 2 + near e f ^ 2))

theorem bad_sound {l1 u1 l2 u2 l3 u3 : ℤ} {x y z : ℝ}
    (hx : (l1 : ℝ) ≤ x * 2^72 ∧ x * 2^72 ≤ u1)
    (hy : (l2 : ℝ) ≤ y * 2^72 ∧ y * 2^72 ≤ u2)
    (hz : (l3 : ℝ) ≤ z * 2^72 ∧ z * 2^72 ≤ u3)
    (h : 0 ≤ shifted h18 x y z)
    (hb : bad l1 u1 l2 u2 l3 u3 = true) : False := by
  unfold bad at hb
  exact not_lt_of_ge (accept (scaleBound hx) (scaleBound hy) (scaleBound hz) h)
    (of_decide_eq_true hb)

-- A strictly negative determinant and a determinant equal to zero.
example : bad 0 0 0 0 0 0 = true := by decide +kernel
example : bad (2^72) (2^72) 0 0 0 0 = false := by decide +kernel

end Thomson.Graph18

#print axioms Thomson.Graph18.bad_sound

/- Source: Dot18.lean -/

/-! Integer bounds for the numerator and the squared denominator in the
projected cosine formula. Only the two radial intervals must be interior. -/
namespace Thomson.Graph18

def num (a c d e f : ℤ) : ℤ := a*2^72 - Box18.prodHi c d e f 1 1

def rlo (a b : ℤ) : ℤ := (2^72)^2 - max (a^2) (b^2)

def rhi (a b : ℤ) : ℤ := (2^72)^2 - Box18.near a b ^ 2

private theorem sqUpper {a b : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x ∧ x ≤ b) :
    x^2 ≤ ((max (a^2) (b^2) : ℤ) : ℝ) := by
  push_cast
  rcases le_total 0 x with hp | hn
  · exact le_max_of_le_right (pow_le_pow_left₀ hp h.2 2)
  · apply le_max_of_le_left
    simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hn) (neg_le_neg h.1) 2

private theorem radius {a b : ℤ} {x : ℝ}
    (h : (a : ℝ) ≤ x*2^72 ∧ x*2^72 ≤ b) (ha : 0 < rlo a b) :
    0 < 1-x^2 ∧ (rlo a b : ℝ) ≤ (1-x^2)*(2^72)^2 ∧
      (1-x^2)*(2^72)^2 ≤ (rhi a b : ℝ) := by
  have E : (1-x^2)*(2^72)^2 = (2^72)^2 - (x*2^72)^2 := by ring
  have hl : (rlo a b : ℝ) ≤ (1-x^2)*(2^72)^2 := by
    rw [E, rlo, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
    exact sub_le_sub (le_refl _) (sqUpper h)
  have hu : (1-x^2)*(2^72)^2 ≤ (rhi a b : ℝ) := by
    rw [E, rhi, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, Int.cast_pow]
    exact sub_le_sub (le_refl _) (Box18.sqBound h)
  have hp : 0 < (rlo a b : ℝ) := by exact_mod_cast ha
  exact ⟨pos_of_mul_pos_left (hp.trans_le hl) (by positivity), hl, hu⟩

theorem dot_bounds {a b c d e f : ℤ} {x y z : ℝ}
    (hx : (a : ℝ) ≤ x*2^72 ∧ x*2^72 ≤ b)
    (hy : (c : ℝ) ≤ y*2^72 ∧ y*2^72 ≤ d)
    (hz : (e : ℝ) ≤ z*2^72 ∧ z*2^72 ≤ f)
    (hc : 0 < rlo c d) (he : 0 < rlo e f) :
    let r := Real.sqrt (1-y^2) * Real.sqrt (1-z^2)
    0 < r ∧ (num a c d e f : ℝ) ≤ (x-y*z)*(2^72)^2 ∧
      ((rlo c d * rlo e f : ℤ) : ℝ) ≤ r^2*(2^72)^4 ∧
      r^2*(2^72)^4 ≤ ((rhi c d * rhi e f : ℤ) : ℝ) := by
  obtain ⟨py,ly,uy⟩ := radius hy hc
  obtain ⟨pz,lz,uz⟩ := radius hz he
  have hp : 0 < (rlo c d : ℝ) := by exact_mod_cast hc
  have hq : 0 < (rlo e f : ℝ) := by exact_mod_cast he
  have hnum : (num a c d e f : ℝ) ≤ (x-y*z)*(2^72)^2 := by
    have ht := Box18.prodBound hy hz
      (show ((1 : ℤ) : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (1 : ℤ) by norm_num)
    rw [num, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [show (x-y*z)*(2^72)^2 = x*2^72*2^72 - y*2^72*(z*2^72)*1 by ring]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hx.1 (by positivity)) ht
  refine ⟨mul_pos (Real.sqrt_pos.2 py) (Real.sqrt_pos.2 pz), hnum, ?_⟩
  rw [mul_pow, Real.sq_sqrt py.le, Real.sq_sqrt pz.le, Int.cast_mul, Int.cast_mul]
  rw [show (1-y^2)*(1-z^2)*(2^72)^4 =
    ((1-y^2)*(2^72)^2)*((1-z^2)*(2^72)^2) by ring]
  exact ⟨mul_le_mul ly lz hq.le (hp.le.trans ly),
    mul_le_mul uy uz (hq.le.trans lz) ((hp.le.trans ly).trans uy)⟩

end Thomson.Graph18

#print axioms Thomson.Graph18.dot_bounds

/- Source: Turn18.lean -/

/-!
One-turn lemma for physical entries, with no cyclic labelling hypothesis.
A ray far enough along a site and offset by a fixed tangent vector can only
meet incident triangles.  Their closed tangent arcs thus cover a full turn.
The open arcs are pairwise disjoint by the physical uniqueness hypothesis.
-/
namespace Thomson.Turn18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.AngleArc Thomson.Sectors Real Set MeasureTheory

noncomputable section

private theorem cap_lt {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j : Fin 11} (h : i ≠ j) : dot (p i) (p j) ≤ 3/5 := by
  have cap := hp.2.2.2.2.2.1
  rcases lt_or_gt_of_ne h with h|h
  · linarith only [cap i j h]
  · rw [dot_comm']; linarith only [cap j i h]

private theorem normalized (z n : Dir) (h : 0 < dot n z) :
    ∃ d : ℝ, 0 < d ∧ dot (fun k => d * z k) (fun k => d * z k) = 1 := by
  have hz : 0 < dot z z := by
    have hd : dot z z = ∑ k, (z k)^2 := by simp [dot,pow_two]
    by_contra! hh
    have hz0 : ∀ k, z k = 0 := by
      intro k
      have l : (z k)^2 ≤ ∑ j, (z j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [← hd] at l
      exact sq_eq_zero_iff.mp (le_antisymm (l.trans hh) (sq_nonneg _))
    simp [dot,hz0] at h
  have ht := Real.sqrt_pos.mpr hz
  refine ⟨1 / √(dot z z),by positivity,?_⟩
  calc
    _ = (1 / √(dot z z))^2 * dot z z := by
      generalize 1 / √(dot z z) = t
      simp only [dot,Fin.sum_univ_three]; ring
    _ = 1 := by rw [div_pow, Real.sq_sqrt hz.le]; field_simp

private theorem incident {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (i : Fin 11) (v : Dir) (hv : dot (p i) v = 0) :
    ∃ f ∈ (fs.filter (fun g => hasVertex g i)).toFinset, ∃ L d : ℝ, 0 < d ∧
      cone p f (fun k => d * (L * p i k + v k)) false := by
  let L := 10 * (1 + dot v v)
  have hL : 0 < L := by simp [L,dot,Fin.sum_univ_three,←sq]; positivity
  let z := fun k => L * p i k + v k
  have mix (n : Dir) : dot n z = L * dot n (p i) + dot n v := by
    simp only [dot,Fin.sum_univ_three,z]; ring
  have hi : dot (p i) z = L := by rw [mix,unit_dot hp.1,hv];ring
  obtain ⟨d,hd,hu⟩ := normalized z (p i) (hi.symm ▸ hL : 0 < dot (p i) z)
  obtain ⟨f,hf,hcone⟩ := hp.2.2.2.1 _ hu
  refine ⟨f,?_,L,d,hd,hcone⟩
  rw [List.mem_toFinset,List.mem_filter]
  refine ⟨hf,?_⟩
  simp only [hasVertex, Bool.or_eq_true, beq_iff_eq]
  by_contra! h
  obtain ⟨n,hn,hh,hb,hc,hub⟩ := hp.2.2.1 f hf
  obtain ⟨r,hr,hr'⟩ := hp.2.2.2.2.2.2
  have half := (DegreeHigh.half_lt_cos hr.1 (by linarith : r < 60)).trans_le
    (DegreeHigh.height_ge hr hn hub)
  obtain ⟨a,b,c,habc,e⟩ := hcone
  obtain ⟨ha,hb0,hc0⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := habc
  have hm (w : Dir) : d * dot w z =
      a * dot w (p f.1) + b * dot w (p f.2.1) + c * dot w (p f.2.2) := by
    calc
      _ = dot w (fun k => d * z k) := by simp only [dot,Fin.sum_univ_three];ring
      _ = _ := by simp only [dot,Fin.sum_univ_three,e];ring
  have hi' := hm (p i)
  rw [hi] at hi'
  have lo : d * L ≤ (a+b+c) * (3/5) := by
    linarith only [hi',mul_le_mul_of_nonneg_left (cap_lt hp h.1.1.symm) ha,
      mul_le_mul_of_nonneg_left (cap_lt hp h.1.2.symm) hb0,
      mul_le_mul_of_nonneg_left (cap_lt hp h.2.symm) hc0]
  have nv : dot n v ≤ L/20 := by
    have hsq : 0 ≤ ∑ k, (n k - v k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [L,dot,Fin.sum_univ_three] at hn hsq ⊢
    linarith only [hn,hsq]
  have zn : dot n z ≤ L * dot n (p f.1) + L/20 := by
    rw [mix]; exact add_le_add (mul_le_mul_of_nonneg_left (hub i) hL.le) nv
  have e' := hm n
  rw [hb,hc] at e'
  have zd := mul_le_mul_of_nonneg_left zn hd.le
  have hiM : 3/2 * (d * L) ≤ a+b+c := by linarith only [lo,mul_pos hd hL]
  have M := mul_le_mul_of_nonneg_right hiM hh.le
  linarith only [zd,e',M,mul_lt_mul_of_pos_left half (mul_pos hd hL),mul_pos hd hL]


private theorem turn_cone {p : Configuration 11} {i a b : Fin 11} {f : Face}
    (rot : Rot f i a b) (z : Dir) (w s t : ℝ) (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (eq : ∀ k, z k = w * p i k + s * p a k + t * p b k) : cone p f z true := by
  rcases rot with rfl | rfl | rfl
  · exact ⟨w,s,t,⟨hw,hs,ht⟩,eq⟩
  · exact ⟨t,w,s,⟨ht,hw,hs⟩,fun k => by dsimp only;rw [eq k];ring⟩
  · exact ⟨s,t,w,⟨hs,ht,hw⟩,fun k => by dsimp only;rw [eq k];ring⟩

private theorem projected_disjoint {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i A : Fin 11} (hρ : 0 < 1 - dot (p i) (p A) ^ 2)
    {g h : Face} (hg : g ∈ fs) (hh : h ∈ fs) {a b a' b' : Fin 11}
    (hrg : Rot g i a b) (hrh : Rot h i a' b') {s t s' t' : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hs0' : 0 < s') (ht0' : 0 < t')
    (hX : s * Xc p i A a + t * Xc p i A b = s' * Xc p i A a' + t' * Xc p i A b')
    (hY : s * Yc p i A a + t * Yc p i A b = s' * Yc p i A a' + t' * Yc p i A b') : g = h := by
  let v := fun k => s * p a k + t * p b k - s' * p a' k - t' * p b' k
  have lin (e : Dir) : dot v e = s * dot (p a) e + t * dot (p b) e - s' * dot (p a') e -
      t' * dot (p b') e := by simp only [v,dot,Fin.sum_univ_three]; ring
  have h1 : dot v (e1 (p i) (p A)) = 0 := by rw [lin];unfold Xc at hX;linarith
  have h2 : dot v (e2 (p i) (p A)) = 0 := by rw [lin];unfold Yc at hY;linarith
  have hv := eq_of_frame_zero (p i) (p A) v (unit_dot hp.1 i) (unit_dot hp.1 A) hρ h1 h2
  let w := 1 + |dot v (p i)|
  have hw : 0 < w := by unfold w; positivity
  have hw' : 0 < w + dot v (p i) := by unfold w;linarith [neg_le_abs (dot v (p i))]
  let z := fun k => w * p i k + s * p a k + t * p b k
  obtain ⟨n,_,hσ,ha,hb,-⟩ := support_rot hrg (hp.2.2.1 g hg)
  have hz : dot n z = (w+s+t) * dot n (p i) := by
    calc
      _ = w * dot n (p i) + s * dot n (p a) + t * dot n (p b) := by
        simp only [z,dot,Fin.sum_univ_three];ring
      _ = _ := by rw [ha,hb];ring
  obtain ⟨d,hd,hu⟩ := normalized z n (by rw [hz]; positivity)
  refine hp.2.2.2.2.1 _ hu g hg h hh ?_ ?_
  · exact turn_cone hrg _ (d*w) (d*s) (d*t) (by positivity) (by positivity)
      (by positivity) (fun k => by simp only [z]; ring)
  · refine turn_cone hrh _ (d*(w+dot v (p i))) (d*s') (d*t') (mul_pos hd hw') (by positivity)
      (by positivity) (fun k => ?_)
    have e := hv k
    change s * p a k + t * p b k - s' * p a' k - t' * p b' k = dot v (p i) * p i k at e
    dsimp only [z]
    linear_combination d * e


private theorem frame_inverse (P A : Dir) (hp : dot P P = 1) (ha : dot A A = 1)
    (x y : ℝ) :
    ∃ v : Dir, dot P v = 0 ∧ dot v (e1 P A) = (1 - dot P A ^ 2) * x ∧
      dot v (e2 P A) = (1 - dot P A ^ 2) * y := by
  let u := e1 P A
  let w := e2 P A
  let v := fun k => x * u k + y * w k
  have lin (e : Dir) : dot v e = x * dot u e + y * dot w e := by
    simp only [v,dot,Fin.sum_univ_three];ring
  have hu : dot u u = 1 - dot P A ^ 2 := by
    simp only [u,e1,dot,Fin.sum_univ_three] at hp ha ⊢
    linear_combination ha + (P 0*A 0 + P 1*A 1 + P 2*A 2)^2 * hp
  have hw : dot w w = 1 - dot P A ^ 2 := by
    calc
      _ = dot P P * dot A A - dot P A ^ 2 := by simp only [w,e2,dot,Fin.sum_univ_three];ring
      _ = _ := by rw [hp,ha,one_mul]
  have huw : dot u w = 0 := by simp only [u,w,e1,e2,dot,Fin.sum_univ_three];ring
  refine ⟨v,?_,?_,?_⟩
  · rw [dot_comm',lin,dot_comm' u P,dot_comm' w P,frame_e1_P P A hp,frame_e2_P];ring
  · change dot v u = _
    rw [lin,hu,dot_comm' w u,huw];ring
  · change dot v w = _
    rw [lin,huw,hw];ring

private theorem closed_rot {p : Configuration 11} {f : Face} {i a b : Fin 11}
    (rot : Rot f i a b) {z : Dir} (h : cone p f z false) :
    ∃ w s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ ∀ k, z k = w * p i k + s * p a k + t * p b k := by
  obtain ⟨u,v,r,e,eq⟩ := h
  obtain ⟨hu,hv,hr⟩ : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r := e
  rcases rot with rfl | rfl | rfl
  · exact ⟨u,v,r,hv,hr,eq⟩
  · exact ⟨v,r,u,hr,hu,fun k => by rw [eq k];dsimp only;ring⟩
  · exact ⟨r,u,v,hu,hv,fun k => by rw [eq k];dsimp only;ring⟩

private theorem planar_cover {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i A : Fin 11} (hρ : 0 < 1 - dot (p i) (p A) ^ 2) (x y : ℝ) :
    ∃ g ∈ (fs.filter (fun f => hasVertex f i)).toFinset, ∃ s t : ℝ,
      0 ≤ s ∧ 0 ≤ t ∧
      x = s * (orientC p i A g).1 + t * (orientC p i A g).2.2.1 ∧
      y = s * (orientC p i A g).2.1 + t * (orientC p i A g).2.2.2 := by
  obtain ⟨v,hv,e₁,e₂⟩ := frame_inverse (p i) (p A) (unit_dot hp.1 i) (unit_dot hp.1 A) x y
  obtain ⟨g,hg,L,d,hd,hcone⟩ := incident hp i v hv
  have hr : Rot g i (others g i).1 (others g i).2 := by
    apply rot_others
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hg)).2
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at h
    tauto
  let a := (others g i).1
  let b := (others g i).2
  obtain ⟨w,s,t,hs,ht,e⟩ := closed_rot hr hcone
  let H := d * (1 - dot (p i) (p A) ^ 2)
  have hH : 0 < H := mul_pos hd hρ
  have formula (q : Dir) (r : ℝ) (h : dot (p i) q = 0)
      (hq : dot v q = (1 - dot (p i) (p A)^2) * r) :
      r = s / H * dot (p a) q + t / H * dot (p b) q := by
    have eq : d * (L * dot (p i) q + dot v q) =
        w * dot (p i) q + s * dot (p a) q + t * dot (p b) q := by
      calc
        _ = dot (fun k => d * (L * p i k + v k)) q := by simp only [dot,Fin.sum_univ_three]; ring
        _ = _ := by simp only [dot,Fin.sum_univ_three,e,a,b]; ring
    rw [h,hq] at eq
    field_simp
    unfold H
    linarith only [eq]
  have ex := formula _ _ (frame_e1_P (p i) (p A) (unit_dot hp.1 i)) e₁
  have ey := formula _ _ (frame_e2_P (p i) (p A)) e₂
  refine ⟨g,hg,?_⟩
  unfold orientC
  split_ifs
  · exact ⟨s/H,t/H,div_nonneg hs hH.le,div_nonneg ht hH.le,ex,ey⟩
  · exact ⟨t/H,s/H,div_nonneg ht hH.le,div_nonneg hs hH.le,
      ex.trans (add_comm _ _),ey.trans (add_comm _ _)⟩


/-- In a non-wrapping oriented sector, nonnegative planar coefficients
force membership in the associated closed argument interval. The formulae
for the endpoint directions use the trigonometry of Angle78.vec_arc. -/
private theorem closed_argument (α₀ u1 u2 w1 w2 : ℝ) (hx : 0 < u1 * w2 - u2 * w1)
    (fit : startAngle α₀ u1 u2 + gapAngle u1 u2 w1 w2 ≤ α₀ + 2 * π)
    {t s r : ℝ} (ht : t ∈ Ioo α₀ (α₀ + 2 * π))
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ex : Real.cos t = s*u1+r*w1) (ey : Real.sin t = s*u2+r*w2) :
    t ∈ Icc (startAngle α₀ u1 u2) (startAngle α₀ u1 u2 + gapAngle u1 u2 w1 w2) := by
  have lag : (u1 * w1 + u2 * w2) ^ 2 + (u1 * w2 - u2 * w1) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring
  have hprod : 0 < (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by nlinarith [sq_nonneg (u1 * w1 + u2 * w2)]
  have hu : 0 < u1 ^ 2 + u2 ^ 2 := by
    by_contra h0'; have h := not_lt.mp h0'
    have h0 : u1 ^ 2 + u2 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hw : 0 < w1 ^ 2 + w2 ^ 2 := by
    by_contra h0'; have h := not_lt.mp h0'
    have h0 : w1 ^ 2 + w2 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, mul_zero] at hprod; exact lt_irrefl _ hprod
  set ru := √(u1 ^ 2 + u2 ^ 2) with hru
  set rw' := √(w1 ^ 2 + w2 ^ 2) with hrw
  have hru0 : 0 < ru := Real.sqrt_pos.mpr hu
  have hrw0 : 0 < rw' := Real.sqrt_pos.mpr hw
  have hru2 : ru ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt hu.le
  have hrw2 : rw' ^ 2 = w1 ^ 2 + w2 ^ 2 := Real.sq_sqrt hw.le
  set c := (u1 * w1 + u2 * w2) / (ru * rw') with hc
  have hone : 1 - c ^ 2 = ((u1 * w2 - u2 * w1) / (ru * rw')) ^ 2 := by
    rw [hc, div_pow, div_pow, mul_pow, hru2, hrw2]
    field_simp
    linear_combination -lag
  have hc2 : c ^ 2 < 1 := by
    have : 0 < ((u1 * w2 - u2 * w1) / (ru * rw')) ^ 2 := by positivity
    linarith
  have hcabs : |c| < 1 := (sq_lt_one_iff_abs_lt_one c).mp hc2
  have hcl : -1 < c := (abs_lt.mp hcabs).1
  have hcr : c < 1 := (abs_lt.mp hcabs).2
  have hγdef : gapAngle u1 u2 w1 w2 = Real.arccos c := rfl
  have hcosγ : Real.cos (gapAngle u1 u2 w1 w2) = c := by
    rw [hγdef]; exact Real.cos_arccos hcl.le hcr.le
  have hsinγ : Real.sin (gapAngle u1 u2 w1 w2) = (u1 * w2 - u2 * w1) / (ru * rw') := by
    rw [hγdef, Real.sin_arccos, hone]
    exact Real.sqrt_sq (by positivity)
  have hγ0 : 0 < gapAngle u1 u2 w1 w2 := by rw [hγdef]; exact Real.arccos_pos.mpr hcr
  have hγπ : gapAngle u1 u2 w1 w2 < π := by rw [hγdef]; exact Real.arccos_lt_pi.mpr hcl
  -- the start angle
  have hz : (⟨u1, u2⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at hu; norm_num at hu
  have hnorm : ‖(⟨u1, u2⟩ : ℂ)‖ = ru := by
    rw [Complex.norm_def, Complex.normSq_mk, hru]; congr 1; ring
  set θ := startAngle α₀ u1 u2 with hθ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ = Complex.arg ⟨u1, u2⟩ - n * (2 * π) :=
    ⟨toIcoDiv Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩), by
      rw [hθ, startAngle]
      linarith [self_sub_toIcoMod_eq_mul Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩)]⟩
  have hcosθ : Real.cos θ = u1 / ru := by
    rw [hn, Real.cos_sub_int_mul_two_pi, Complex.cos_arg hz, hnorm]
  have hsinθ : Real.sin θ = u2 / ru := by
    rw [hn, Real.sin_sub_int_mul_two_pi, Complex.sin_arg, hnorm]
  have hθmem : θ ∈ Ico α₀ (α₀ + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos α₀ _
  -- the end direction
  have hn1 : u1 * (u1 * w1 + u2 * w2) - u2 * (u1 * w2 - u2 * w1) = w1 * ru ^ 2 := by
    rw [hru2]; ring
  have hn2 : u2 * (u1 * w1 + u2 * w2) + u1 * (u1 * w2 - u2 * w1) = w2 * ru ^ 2 := by
    rw [hru2]; ring
  have hcosend : Real.cos (θ + gapAngle u1 u2 w1 w2) = w1 / rw' := by
    rw [Real.cos_add, hcosθ, hsinθ, hcosγ, hsinγ, hc]
    have e : u1 / ru * ((u1 * w1 + u2 * w2) / (ru * rw')) -
        u2 / ru * ((u1 * w2 - u2 * w1) / (ru * rw')) =
        (u1 * (u1 * w1 + u2 * w2) - u2 * (u1 * w2 - u2 * w1)) / (ru ^ 2 * rw') := by
      field_simp
    rw [e, hn1]
    field_simp
  have hsinend : Real.sin (θ + gapAngle u1 u2 w1 w2) = w2 / rw' := by
    rw [Real.sin_add, hcosθ, hsinθ, hcosγ, hsinγ, hc]
    have e : u2 / ru * ((u1 * w1 + u2 * w2) / (ru * rw')) +
        u1 / ru * ((u1 * w2 - u2 * w1) / (ru * rw')) =
        (u2 * (u1 * w1 + u2 * w2) + u1 * (u1 * w2 - u2 * w1)) / (ru ^ 2 * rw') := by
      field_simp
    rw [e, hn2]
    field_simp
  have hsin1 : 0 ≤ Real.sin (t - θ) := by
    rw [Real.sin_sub,ex,ey,hcosθ,hsinθ]
    convert div_nonneg (mul_nonneg hr hx.le) hru0.le using 1
    ring
  have hsin2 : 0 ≤ Real.sin (θ + gapAngle u1 u2 w1 w2 - t) := by
    rw [Real.sin_sub,ex,ey,hcosend,hsinend]
    convert div_nonneg (mul_nonneg hs hx.le) hrw0.le using 1
    ring
  have restrict (d : ℝ) (h : π < d) (h' : d < 2 * π) : Real.sin d < 0 := by
    rw [← Real.sin_sub_two_pi d]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  change θ + gapAngle u1 u2 w1 w2 ≤ _ at fit
  constructor
  · change θ ≤ t
    by_contra! hl
    by_cases h' : -π < t - θ
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h').not_ge hsin1
    · exact (restrict _ (by linarith) (by linarith [ht.1])).not_ge hsin2
  · change t ≤ θ + gapAngle u1 u2 w1 w2
    by_contra! hl
    by_cases h' : -π < θ + gapAngle u1 u2 w1 w2 - t
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h').not_ge hsin2
    · exact (restrict _ (by linarith) (by linarith [ht.2,hθmem.1])).not_ge hsin1


/-- Extending Angle78.arcs_sum_le: its no-wrap argument applies to the chosen start,
then the reverse inequality comes from the cover by closed intervals. -/
private theorem arcs_sum_full {ι β : Type*} (S : Finset ι) (d : ℝ → β) (hd : ∀ t, d (t + 2 * π) = d t)
    (C : ι → Set β) (α γ : ι → ℝ) (f₀ : ι) (hf₀ : f₀ ∈ S)
    (hα : ∀ g ∈ S, α f₀ ≤ α g ∧ α g < α f₀ + 2 * π)
    (hγ : ∀ g ∈ S, 0 < γ g ∧ γ g ≤ 2 * π)
    (harc : ∀ g ∈ S, ∀ t ∈ Ioo (α g) (α g + γ g), d t ∈ C g)
    (hdisj : ∀ g ∈ S, ∀ h ∈ S, g ≠ h → Disjoint (C g) (C h))
    (cover : (∀ g ∈ S, α g + γ g ≤ α f₀ + 2 * π) →
      ∀ t ∈ Ioo (α f₀) (α f₀ + 2 * π), ∃ g ∈ S, t ∈ Icc (α g) (α g + γ g)) :
    ∑ g ∈ S, γ g = 2 * π := by
  have fit : ∀ g ∈ S, α g + γ g ≤ α f₀ + 2 * π := by
    intro g hg
    by_cases hgf : g = f₀
    · subst hgf; linarith [(hγ g hg).2]
    by_contra H0
    have H := not_le.mp H0
    set m := min (γ f₀) (α g + γ g - (α f₀ + 2 * π)) with hm
    have hm0 : 0 < m := lt_min (hγ f₀ hf₀).1 (by linarith)
    have hm1 : m ≤ γ f₀ := min_le_left _ _
    have hm2 : m ≤ α g + γ g - (α f₀ + 2 * π) := min_le_right _ _
    set t := α f₀ + 2 * π + m / 2 with htdef
    have ht1 : t ∈ Ioo (α g) (α g + γ g) := ⟨by linarith [(hα g hg).2], by linarith⟩
    have ht2 : t - 2 * π ∈ Ioo (α f₀) (α f₀ + γ f₀) := ⟨by linarith, by linarith⟩
    have e : d t = d (t - 2 * π) := by rw [← hd (t - 2 * π), sub_add_cancel]
    exact Set.disjoint_left.mp (hdisj g hg f₀ hf₀ hgf) (harc g hg t ht1)
      (e ▸ harc f₀ hf₀ _ ht2)
  refine le_antisymm (arcs_sum_le S d hd C α γ f₀ hf₀ hα hγ harc hdisj) ?_
  have sub : Ioo (α f₀) (α f₀ + 2 * π) ⊆ ⋃ g ∈ S, Icc (α g) (α g + γ g) := by
    intro t ht
    obtain ⟨g,hg,htg⟩ := cover fit t ht
    exact mem_iUnion₂.mpr ⟨g,hg,htg⟩
  have hle : volume (Ioo (α f₀) (α f₀ + 2 * π)) ≤
      ∑ g ∈ S, volume (Icc (α g) (α g + γ g)) :=
    (measure_mono sub).trans (measure_biUnion_finset_le S _)
  simp only [Real.volume_Ioo,Real.volume_Icc,add_sub_cancel_left] at hle
  have hnonneg (g) (hg : g ∈ S) : 0 ≤ γ g := (hγ g hg).1.le
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hnonneg)).mp hle


/-- Physical angle equality. The frame and orientation convention is that of
`Sectors.angle_sum_le`, with strict disjointness transported directly from closed-mesh data. -/
theorem angle_sum_eq {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      Real.arccos (cosGap p i (others g i).1 (others g i).2) = 2 * π := by
  have hs := hp.1
  have hlt (j k : Fin 11) (h : j ≠ k) : dot (p j) (p k) < 1 :=
    lt_of_le_of_lt (cap_lt hp h) (by norm_num)
  set T := (fs.filter (fun g => hasVertex g i)).toFinset with hT
  have memT : ∀ g ∈ T, g ∈ fs ∧ Rot g i (others g i).1 (others g i).2 := by
    intro g hg
    rw [hT, List.mem_toFinset, List.mem_filter] at hg
    refine ⟨hg.1, rot_others g i ?_⟩
    have h2 := hg.2
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at h2
    tauto
  obtain ⟨f₀,hf₀,-⟩ := incident hp i 0 (by simp [dot])
  obtain ⟨hf₀fs, hr₀⟩ := memT f₀ hf₀
  have hdist₀ := rot_distinct hr₀ (hcorner f₀ hf₀fs)
  obtain ⟨n₀, hn₀, hσ₀, ha₀, -, -⟩ := support_rot hr₀ (hp.2.2.1 f₀ hf₀fs)
  set A := (others f₀ i).1 with hAdef
  have hlow : -1 < dot (p i) (p A) := by
    have h := Thomson.DegreeHigh.plane_pair_dot hs hn₀ (rfl : dot n₀ (p i) = dot n₀ (p i)) ha₀
    nlinarith [pow_pos hσ₀ 2]
  have hup : dot (p i) (p A) < 1 := hlt i A hdist₀.1
  have hρ : 0 < 1 - dot (p i) (p A) ^ 2 := by nlinarith
  have hcross : ∀ g ∈ T, crossC p i A g ≠ 0 := by
    intro g hg
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hia, hib, hab⟩ := rot_distinct hrg (hcorner g hgfs)
    obtain ⟨n, hn, hσ, hna, hnb, -⟩ := support_rot hrg (hp.2.2.1 g hgfs)
    have hdet := det3_ne_zero (p i) (p (others g i).1) (p (others g i).2) n (unit_dot hs i)
      (unit_dot hs _) (unit_dot hs _) hn hσ hna hnb (hlt _ _ hia) (hlt _ _ hib) (hlt _ _ hab)
    have hfc := frame_cross (p i) (p A) (p (others g i).1) (p (others g i).2) (unit_dot hs i)
      (unit_dot hs A)
    unfold crossC Xc Yc
    rw [hfc]
    exact mul_ne_zero hρ.ne' hdet
  set α₀ := Complex.arg ⟨(orientC p i A f₀).1, (orientC p i A f₀).2.1⟩ with hα₀
  have hst : startAngle α₀ (orientC p i A f₀).1 (orientC p i A f₀).2.1 = α₀ := by
    unfold startAngle
    rw [← hα₀]
    exact toIcoMod_eq_self Real.two_pi_pos |>.mpr ⟨le_refl _, by linarith [Real.two_pi_pos]⟩
  have key := arcs_sum_full T (fun t => (Real.cos t, Real.sin t))
    (fun t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]) (coneC p i A)
    (fun g => startAngle α₀ (orientC p i A g).1 (orientC p i A g).2.1)
    (fun g => gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
      (orientC p i A g).2.2.2) f₀ hf₀ ?_ ?_ ?_ ?_ ?_
  · calc ∑ g ∈ T, Real.arccos (cosGap p i (others g i).1 (others g i).2)
        = ∑ g ∈ T, gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
            (orientC p i A g).2.2.2 :=
          Finset.sum_congr rfl (fun g _ => (orient_gap hs i A g hρ).symm)
      _ = 2 * π := key
  · intro g hg
    have hmem := (vec_arc α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))).2.2.1
    dsimp only
    rw [hst]
    exact ⟨hmem.1, hmem.2⟩
  · intro g hg
    have hv := vec_arc α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))
    exact ⟨hv.1, by linarith [hv.2.1, Real.pi_pos]⟩
  · intro g hg t ht
    exact orient_arc p i A g (hcross g hg) α₀ t ht
  · intro g hg h hh hne
    rw [Set.disjoint_left]
    rintro z ⟨s, t, hs0, ht0, hz1, hz2⟩ ⟨s', t', hs0', ht0', hz1', hz2'⟩
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hhfs, hrh⟩ := memT h hh
    exact hne (projected_disjoint hp hρ hgfs hhfs hrg hrh hs0 ht0 hs0' ht0'
      (hz1.symm.trans hz1') (hz2.symm.trans hz2'))
  · intro fit t ht
    obtain ⟨g,hg,s,r,hs0,hr0,ex,ey⟩ := planar_cover hp hρ (Real.cos t) (Real.sin t)
    have hf := fit g hg
    dsimp only at ht hf
    rw [hst] at ht hf
    exact ⟨g,hg,closed_argument α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))
      hf ht hs0 hr0 ex ey⟩

theorem angle_sum_list {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2)
    (nd : fs.Nodup) (i : Fin 11) :
    ((fs.filter (fun g => hasVertex g i)).map (fun g =>
      Real.arccos (cosGap p i (others g i).1 (others g i).2))).sum = 2 * π := by
  rw [← List.sum_toFinset _ (nd.filter _)]
  exact angle_sum_eq hp hcorner i

#print axioms angle_sum_eq
#print axioms angle_sum_list

end
end Thomson.Turn18

/- Source: Seven18.lean -/

/-! Shared two-star obstruction. The three universal face inequalities
are explicit hypotheses, independent of catalog labels and graph IDs. -/
namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Real

def SevenBounds : Prop :=
  ∀ {p : Configuration 11} {fs : List Face}, physical p fs →
    ∀ {f : Face}, f ∈ fs → ∀ {i j k : Fin 11},
    (i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) → (j=f.1 ∨ j=f.2.1 ∨ j=f.2.2) →
    (k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) → i ≠ j → i ≠ k → j ≠ k →
    829 * dot (p j) (p k) + 543 * dot (p i) (p k) +
      1000 * Real.arccos (cosGap p i j k) + 871 * Real.arccos (cosGap p j i k) ≤ 3220 ∧
    1000 * Real.arccos (cosGap p i j k) - 543 * dot (p i) (p k) -
      543 * dot (p i) (p j) ≤ 1800 ∧
    871 * Real.arccos (cosGap p i j k) - 829 * dot (p i) (p j) ≤ 1720


/-- Only finite label data are in this test. In particular, no arithmetic
angle values or inequality margins are embedded. -/
private abbrev shape (fs : List Face) : Prop :=
  (∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) ∧ fs.Nodup ∧
    fs.filter (fun f => hasVertex f 0) = [(0,1,2), (0,1,3), (0,2,3)] ∧
    fs.filter (fun f => hasVertex f 1) = [(0,1,2), (0,1,3), (1,2,4), (1,3,4)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
private theorem shape_ids (t : Fin 1249) (ht : t.val ∈ [0,18,20,45,78,79,101]) :
    shape (faces t) := by
  have eq : t = 0 ∨ t = 18 ∨ t = 20 ∨ t = 45 ∨ t = 78 ∨ t = 79 ∨ t = 101 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [Fin.ext_iff]
    exact ht
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem two_stars {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hs : shape fs) (bounds : SevenBounds) : False := by
  obtain ⟨hc,nd,star0,star1⟩ := hs
  have e0 := Turn18.angle_sum_list hp hc nd 0
  have e1 := Turn18.angle_sum_list hp hc nd 1
  rw [star0] at e0
  rw [star1] at e1
  norm_num [others] at e0 e1
  rw [cosGap_symm p 1 2 0,cosGap_symm p 1 3 0] at e1
  have visible {f : Face} (h : f ∈ [(0,1,2), (0,1,3), (1,2,4), (1,3,4)]) : f ∈ fs := by
    rw [← star1] at h
    exact (List.mem_filter.mp h).1
  have h012 : (0,1,2) ∈ fs := visible (by decide)
  have h013 : (0,1,3) ∈ fs := visible (by decide)
  have h023 : (0,2,3) ∈ fs := by
    have h : (0,2,3) ∈ fs.filter (fun f => hasVertex f 0) := by rw [star0]; decide
    exact (List.mem_filter.mp h).1
  have h124 : (1,2,4) ∈ fs := visible (by decide)
  have h134 : (1,3,4) ∈ fs := visible (by decide)
  have use {i j k : Fin 11} (hf : (i,j,k) ∈ fs) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
    bounds hp hf (i:=i) (j:=j) (k:=k) (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)) hij hik hjk
  have a := (use h012 (by decide) (by decide) (by decide)).1
  have b := (use h013 (by decide) (by decide) (by decide)).1
  have c := (use h023 (by decide) (by decide) (by decide)).2.1
  have d := (use h124 (by decide) (by decide) (by decide)).2.2
  have e := (use h134 (by decide) (by decide) (by decide)).2.2
  have impossible : 1871 * (2 * π) ≤ (11680 : ℝ) := by
    linarith only [a,b,c,d,e,e0,e1]
  linarith only [impossible,Real.pi_gt_d2]

theorem seven (g : ℕ) (hg : g ∈ [0,18,20,45,78,79,101]) (p : Configuration 11)
    (h : Registered.Cell g p) (bounds : SevenBounds) : False := by
  obtain ⟨t,rfl,σ,hp⟩ := h
  exact two_stars hp (shape_ids t hg) bounds

end Thomson.Graph18
#print axioms Thomson.Graph18.seven

/- Source: Checker18.lean -/

namespace Thomson.Graph18

inductive Row where
  | first | second | third

inductive Witness where
  | reject
  | price (k l : Nat)
  | cutX (s t : Witness)
  | cutY (s t : Witness)
  | cutZ (s t : Witness)

def left18 : ℤ := -1066000186801371010955
def right18 : ℤ := 2676289284080727414271

def goodA (a c d e f : ℤ) (k : ℕ) : Bool :=
  decide (0 < rlo c d) && decide (0 < rlo e f) &&
  aok (num a c d e f) (rlo c d * rlo e f) (rhi c d * rhi e f) k

def priceOK (r : Row) (a b c d e f : ℤ) (k l : ℕ) : Bool :=
  match r with
  | .first => goodA a c d e f k && goodA c a b e f l &&
      decide (1024*(829*b + 543*d) + 2^72*(1000*(k:ℤ) + 871*l) ≤ 2^72*1024*3220)
  | .second => goodA a c d e f k &&
      decide (1024*(-543*c - 543*e) + 2^72*(1000*(k:ℤ)) ≤ 2^72*1024*1800)
  | .third => goodA a c d e f k &&
      decide (1024*(-829*e) + 2^72*(871*(k:ℤ)) ≤ 2^72*1024*1720)

def check18 (t : Witness) (r : Row) (a b c d e f : ℤ) : Bool :=
  match t with
  | .reject => bad a b c d e f
  | .price k l => priceOK r a b c d e f k l
  | .cutX s t => check18 s r a ((a+b)/2) c d e f && check18 t r ((a+b)/2) b c d e f
  | .cutY s t => check18 s r a b c ((c+d)/2) e f && check18 t r a b ((c+d)/2) d e f
  | .cutZ s t => check18 s r a b c d e ((e+f)/2) && check18 t r a b c d ((e+f)/2) f
end Thomson.Graph18

/- Source: Sound18.lean -/

namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real

set_option maxHeartbeats 2000000

abbrev Inside (a b : ℤ) (x : ℝ) : Prop :=
  (a:ℝ) ≤ x*2^72 ∧ x*2^72 ≤ b

noncomputable def θ (x y z : ℝ) : ℝ :=
  arccos ((x-y*z)/(√(1-y^2)*√(1-z^2)))

def Holds (r : Row) (x y z : ℝ) : Prop :=
  match r with
  | .first => 829*x + 543*y + 1000*θ x y z + 871*θ y x z ≤ 3220
  | .second => 1000*θ x y z - 543*y - 543*z ≤ 1800
  | .third => 871*θ x y z - 829*z ≤ 1720

variable {a b c d e f : ℤ} {x y z : ℝ} {r : Row} {k l : ℕ}

theorem angle_le (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (ha : goodA a c d e f k = true) : θ x y z ≤ (k:ℝ)/1024 := by
  simp only [goodA, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hc,he⟩,ak⟩ := ha
  obtain ⟨hd,hn,hl,hu⟩ := dot_bounds hx hy hz hc he
  exact aok_sound ak hd hn hl hu

theorem price_sound (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (ha : priceOK r a b c d e f k l = true) : Holds r x y z := by
  cases r <;> simp only [priceOK, Bool.and_eq_true, decide_eq_true_eq, Holds] at *
  · obtain ⟨⟨hk,hl⟩,hi⟩ := ha
    have hr := (Int.cast_le (R:=ℝ)).mpr hi
    push_cast at hr
    linarith only [hx.2,hy.2,hr,angle_le hx hy hz hk,angle_le hy hx hz hl]
  · obtain ⟨hk,hi⟩ := ha
    have hr := (Int.cast_le (R:=ℝ)).mpr hi
    push_cast at hr
    linarith only [hy.1,hz.1,hr,angle_le hx hy hz hk]
  · obtain ⟨hk,hi⟩ := ha
    have hr := (Int.cast_le (R:=ℝ)).mpr hi
    push_cast at hr
    linarith only [hz.1,hr,angle_le hx hy hz hk]

theorem check_sound (t : Witness) (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (hg : 0 ≤ shifted h18 x y z) (h : check18 t r a b c d e f = true) :
    Holds r x y z := by
  induction t generalizing a b c d e f with
  | reject => exact (bad_sound hx hy hz hg h).elim
  | price k l => exact price_sound (k:=k) (l:=l) hx hy hz h
  | cutX s t ih jh =>
    simp only [check18,Bool.and_eq_true] at h
    rcases le_total (x*2^72) (((a+b)/2:ℤ):ℝ) with hL|hR
    · exact ih ⟨hx.1,hL⟩ hy hz h.1
    · exact jh ⟨hR,hx.2⟩ hy hz h.2
  | cutY s t ih jh =>
    simp only [check18,Bool.and_eq_true] at h
    rcases le_total (y*2^72) (((c+d)/2:ℤ):ℝ) with hL|hR
    · exact ih hx ⟨hy.1,hL⟩ hz h.1
    · exact jh hx ⟨hR,hy.2⟩ hz h.2
  | cutZ s t ih jh =>
    simp only [check18,Bool.and_eq_true] at h
    rcases le_total (z*2^72) (((e+f)/2:ℤ):ℝ) with hL|hR
    · exact ih hx hy ⟨hz.1,hL⟩ h.1
    · exact jh hx hy ⟨hR,hz.2⟩ h.2

end Thomson.Graph18

/- Source: Traces18.lean -/
namespace Thomson.Graph18
set_option maxRecDepth 9000
set_option maxHeartbeats 0
def witness2 : Witness := (.cutX (.cutY (.cutZ (.cutX (.cutY .reject (.cutZ .reject (.price 1881 0))) (.price 1694 0)) (.price 2032 0)) (.cutZ (.cutX (.cutY (.cutZ (.cutX .reject (.price 1747 0)) (.price 1937 0)) (.cutZ (.cutY (.cutX (.cutZ .reject (.price 1863 0)) (.price 1748 0)) (.cutX (.cutZ (.cutY (.cutX .reject .reject) (.cutX .reject (.price 1751 0))) (.price 1879 0)) (.price 1755 0))) (.cutY (.price 1976 0) (.cutZ (.price 1947 0) (.price 2027 0))))) (.price 1768 0)) (.cutX (.cutY (.cutZ (.price 2051 0) (.price 2227 0)) (.cutZ (.cutY (.price 2127 0) (.cutX (.cutZ (.price 2118 0) (.price 2227 0)) (.price 2073 0))) (.cutY (.price 2366 0) (.cutZ (.price 2366 0) (.cutX (.cutY (.price 2456 0) (.cutZ (.price 2456 0) (.cutX .reject (.price 2451 0)))) (.price 2347 0)))))) (.price 2162 0)))) (.cutY (.price 1533 0) (.cutZ (.price 1532 0) (.price 1838 0))))
#time theorem ok2 : check18 witness2 .third left18 right18 left18 right18 left18 right18 = true := by decide +kernel
def witness1 : Witness := (.cutX (.cutY (.cutZ (.cutX (.cutY .reject (.cutZ .reject (.cutY .reject (.cutZ .reject (.price 1881 0))))) (.cutY (.cutZ .reject (.price 1645 0)) (.price 1670 0))) (.cutX (.cutY (.cutZ (.cutX .reject (.price 1747 0)) (.price 1887 0)) (.cutZ (.cutY (.price 1891 0) (.price 1937 0)) (.price 2027 0))) (.price 1768 0))) (.cutZ (.cutX (.cutY (.cutZ (.cutX .reject (.price 1747 0)) (.cutZ (.price 1891 0) (.price 1937 0))) (.cutZ (.price 1887 0) (.price 2027 0))) (.price 1768 0)) (.cutX (.cutY (.cutZ (.cutX (.cutY (.price 1990 0) (.price 2051 0)) (.price 1925 0)) (.cutZ (.price 2127 0) (.cutX (.cutY (.price 2118 0) (.price 2227 0)) (.price 2073 0)))) (.cutZ (.cutY (.price 2127 0) (.cutX (.cutZ (.price 2118 0) (.price 2227 0)) (.price 2073 0))) (.cutY (.cutZ (.price 2229 0) (.cutX (.cutZ (.price 2291 0) (.cutX (.cutY (.price 2291 0) (.cutY (.price 2327 0) (.price 2366 0))) (.price 2276 0))) (.price 2191 0))) (.cutZ (.cutX (.cutY (.price 2291 0) (.cutX (.cutZ (.price 2291 0) (.cutY (.price 2327 0) (.price 2366 0))) (.price 2276 0))) (.price 2191 0)) (.cutX (.cutY (.cutZ (.cutX (.cutY (.price 2327 0) (.price 2365 0)) (.price 2275 0)) (.cutX (.cutY (.cutZ (.price 2366 0) (.cutX .reject (.price 2360 0))) (.cutZ (.cutX .reject (.price 2360 0)) .reject)) (.price 2355 0))) (.cutZ (.cutX (.cutY (.cutZ (.price 2366 0) (.cutX .reject (.price 2360 0))) (.cutZ (.cutX .reject (.price 2360 0)) .reject)) (.price 2355 0)) (.cutX .reject (.cutX (.cutY (.price 2400 0) (.cutZ (.price 2400 0) .reject)) (.price 2398 0))))) (.price 2347 0)))))) (.cutY (.price 1930 0) (.cutZ (.price 1930 0) (.price 2162 0)))))) (.cutY (.price 1533 0) (.cutZ (.price 1532 0) (.price 1838 0))))
#time theorem ok1 : check18 witness1 .second left18 right18 left18 right18 left18 right18 = true := by decide +kernel
def witness0 : Witness := (.cutX (.cutY (.cutZ (.cutX (.cutY .reject (.cutZ .reject (.cutY .reject (.price 1881 1542)))) (.cutY (.cutZ .reject (.cutX .reject (.cutZ .reject (.cutY .reject (.price 1534 1774))))) (.cutZ (.cutX .reject (.price 1542 1636)) (.cutX (.price 1669 1650) (.price 1566 1669))))) (.cutX (.cutY (.cutZ (.cutX .reject (.cutY .reject (.price 1745 1745))) (.cutZ (.cutX (.cutY .reject (.price 1863 1704)) (.cutY (.price 1704 1863) (.price 1745 1745))) (.cutX (.cutY (.price 1823 1823) (.price 1879 1695)) (.cutY (.price 1695 1879) (.price 1752 1752))))) (.cutZ (.cutY (.cutX (.price 1891 1616) (.price 1779 1634)) (.cutX (.price 1937 1511) (.price 1822 1530))) (.cutY (.cutZ (.cutX (.price 1914 1588) (.price 1796 1629)) (.cutX (.price 1947 1572) (.price 1819 1627))) (.cutZ (.cutX (.price 1976 1477) (.price 1854 1519)) (.cutX (.price 2027 1456) (.price 1894 1511)))))) (.cutY (.cutZ (.cutX (.cutY (.price 1616 1891) (.price 1634 1779)) (.cutY (.price 1511 1937) (.price 1530 1822))) (.cutX (.cutZ (.cutY (.price 1588 1914) (.price 1629 1796)) (.cutY (.price 1572 1947) (.price 1627 1819))) (.cutZ (.cutY (.price 1477 1976) (.price 1519 1854)) (.cutY (.price 1456 2027) (.price 1511 1894))))) (.cutZ (.cutX (.cutY (.price 1669 1669) (.price 1710 1562)) (.cutY (.price 1562 1710) (.price 1600 1600))) (.cutX (.cutY (.price 1694 1694) (.price 1766 1575)) (.cutY (.cutZ (.price 1567 1736) (.price 1573 1766)) (.cutZ (.price 1619 1619) (.cutX (.price 1641 1606) (.price 1581 1641))))))))) (.cutZ (.cutX (.cutY (.cutZ (.cutX .reject (.price 1747 1463)) (.cutZ (.cutX (.price 1891 1439) (.price 1779 1437)) (.cutX (.price 1937 1422) (.price 1822 1431)))) (.cutZ (.price 1887 1278) (.cutY (.price 1976 1229) (.price 2027 1118)))) (.cutY (.cutZ (.price 1635 1440) (.cutX (.price 1710 1446) (.price 1600 1463))) (.cutZ (.price 1631 1229) (.cutX (.price 1766 1236) (.price 1641 1253))))) (.cutX (.cutY (.cutZ (.cutX (.cutY (.price 1990 1406) (.price 2051 1299)) (.cutY (.price 1870 1426) (.price 1925 1320))) (.cutZ (.cutX (.cutY (.price 2045 1366) (.cutX (.price 2127 1226) (.price 2058 1251))) (.cutY (.price 1918 1409) (.cutX (.price 1990 1274) (.price 1925 1296)))) (.cutX (.cutY (.cutZ (.price 2079 1338) (.cutX (.price 2118 1286) (.price 2047 1321))) (.cutZ (.cutX (.price 2173 1183) (.price 2100 1215)) (.cutX (.price 2227 1156) (.price 2149 1194)))) (.cutY (.cutZ (.price 1946 1395) (.cutX (.price 1978 1354) (.price 1910 1386))) (.cutZ (.cutX (.price 2029 1246) (.price 1961 1276)) (.cutX (.price 2073 1229) (.price 2001 1263))))))) (.cutZ (.cutY (.cutX (.cutZ (.price 2045 1188) (.price 2127 1163)) (.price 1990 1211)) (.cutX (.cutZ (.price 2118 1072) (.cutY (.price 2173 1043) (.price 2227 979))) (.cutZ (.price 1978 1097) (.cutY (.price 2029 1080) (.price 2073 1019))))) (.cutY (.cutZ (.cutX (.cutX (.cutY (.price 2175 1104) (.price 2229 1039)) (.price 2152 1131)) (.cutX (.price 2078 1156) (.price 2007 1179))) (.cutX (.cutZ (.cutX (.cutY (.price 2228 1051) (.price 2291 981)) (.cutY (.price 2151 1087) (.price 2209 1019))) (.cutX (.cutY (.price 2291 1018) (.cutY (.price 2327 944) (.price 2366 906))) (.cutY (.price 2208 1059) (.price 2276 988)))) (.cutZ (.cutX (.cutY (.price 2077 1120) (.price 2130 1055)) (.price 2055 1152)) (.cutX (.cutY (.price 2129 1098) (.price 2191 1029)) (.cutY (.price 2053 1134) (.price 2110 1066)))))) (.cutZ (.cutX (.cutY (.cutX (.price 2291 973) (.price 2209 1003)) (.cutX (.cutZ (.price 2291 903) (.price 2366 870)) (.cutZ (.price 2208 935) (.price 2276 907)))) (.cutY (.cutX (.price 2130 1031) (.price 2055 1056)) (.cutX (.price 2191 964) (.price 2110 991)))) (.cutX (.cutY (.cutZ (.cutX (.price 2365 908) (.price 2275 949)) (.cutX (.cutY (.price 2409 866) (.cutZ (.price 2408 825) .reject)) (.cutX (.price 2355 891) (.price 2307 914)))) (.cutZ (.cutX (.cutY (.price 2408 830) (.cutZ (.price 2409 789) .reject)) (.cutX (.price 2355 853) (.price 2307 874))) (.cutX .reject (.cutX (.cutY (.price 2400 809) (.cutZ (.price 2400 766) .reject)) (.cutY (.price 2350 834) (.price 2398 792)))))) (.cutY (.cutZ (.cutX (.price 2191 986) (.price 2111 1020)) (.cutX (.cutY (.price 2225 957) (.price 2262 919)) (.cutX (.price 2175 977) (.price 2133 996)))) (.cutZ (.cutX (.cutY (.price 2225 914) (.price 2262 876)) (.price 2175 950)) (.cutX (.cutY (.cutZ (.price 2262 881) (.price 2302 861)) (.cutZ (.price 2302 841) (.cutX (.price 2347 794) (.price 2298 820)))) (.cutX (.cutY (.price 2211 902) (.price 2251 863)) (.cutY (.price 2168 923) (.price 2206 884))))))))))) (.cutY (.cutZ (.cutX (.cutY (.price 1755 1459) (.price 1804 1354)) (.cutY (.price 1641 1497) (.price 1685 1392))) (.cutX (.cutZ (.cutY (.price 1795 1457) (.cutX (.price 1861 1320) (.price 1798 1346))) (.cutY (.cutZ (.price 1818 1454) (.cutX (.price 1844 1419) (.price 1779 1453))) (.cutZ (.cutX (.price 1894 1305) (.price 1828 1336)) (.cutX (.price 1930 1297) (.price 1862 1331))))) (.cutZ (.cutY (.price 1675 1509) (.cutX (.price 1735 1372) (.price 1673 1397))) (.cutY (.cutX (.price 1714 1490) (.price 1650 1523)) (.cutX (.cutZ (.price 1763 1366) (.price 1794 1366)) (.cutZ (.price 1699 1396) (.price 1727 1399))))))) (.cutZ (.cutX (.cutY (.price 1861 1246) (.price 1930 1133)) (.cutY (.price 1735 1285) (.price 1794 1174))) (.cutX (.cutY (.cutZ (.cutX (.price 1937 1204) (.price 1870 1231)) (.cutZ (.cutX (.price 1982 1183) (.price 1911 1215)) (.cutX (.cutY (.price 1979 1169) (.price 2032 1103)) (.cutY (.price 1907 1206) (.price 1958 1141))))) (.cutZ (.cutY (.cutX (.price 1982 1082) (.price 1911 1111)) (.cutX (.price 2032 1018) (.price 1958 1048))) (.cutY (.cutZ (.cutX (.price 2034 1053) (.price 1959 1088)) (.cutX (.cutY (.price 2062 1035) (.price 2093 999)) (.price 2013 1074))) (.cutZ (.cutX (.price 2093 985) (.price 2013 1021)) (.cutX (.cutY (.price 2126 963) (.cutZ (.price 2126 925) (.price 2162 911))) (.cutX (.price 2077 984) (.price 2035 1003))))))) (.cutY (.cutZ (.cutX (.price 1803 1258) (.price 1737 1283)) (.cutX (.cutZ (.price 1842 1246) (.cutY (.price 1837 1241) (.price 1885 1177))) (.cutZ (.price 1773 1276) (.cutY (.price 1768 1275) (.price 1813 1212))))) (.cutZ (.cutX (.price 1885 1139) (.price 1813 1165)) (.cutX (.cutY (.cutZ (.price 1886 1120) (.price 1936 1111)) (.cutZ (.price 1936 1054) (.cutX (.price 1995 1022) (.price 1955 1041)))) (.cutY (.cutZ (.price 1815 1151) (.price 1862 1146)) (.cutZ (.price 1862 1086) (.cutX (.price 1916 1059) (.price 1877 1077))))))))))))) (.cutY (.cutZ (.cutX (.cutY (.cutZ (.cutX .reject (.cutY .reject (.price 1360 1744))) (.cutZ (.cutX (.price 1440 1873) (.price 1336 1891)) (.cutX (.cutY (.price 1422 1906) (.price 1431 1796)) (.cutY (.price 1317 1937) (.price 1327 1822))))) (.cutZ (.price 1440 1635) (.cutY (.price 1446 1710) (.price 1463 1600)))) (.cutY (.cutZ (.cutX (.price 1278 1868) (.price 1168 1884)) (.cutX (.cutZ (.price 1229 1914) (.cutY (.price 1208 1976) (.price 1219 1854))) (.cutZ (.price 1118 1947) (.cutY (.price 1094 2027) (.price 1107 1894))))) (.cutZ (.price 1229 1631) (.cutX (.price 1254 1736) (.price 1144 1766))))) (.cutX (.cutY (.cutZ (.cutX (.cutY (.cutZ (.price 1406 1944) (.price 1388 1990)) (.price 1426 1870)) (.cutY (.cutZ (.price 1299 1990) (.cutX (.price 1278 2019) (.price 1221 2051))) (.price 1320 1925))) (.cutZ (.cutX (.cutY (.cutX (.price 1366 2009) (.price 1309 2045)) (.price 1409 1918)) (.cutY (.cutX (.price 1251 2084) (.price 1191 2127)) (.cutX (.price 1296 1953) (.price 1238 1990)))) (.cutX (.cutY (.cutZ (.cutX (.price 1338 2038) (.price 1277 2079)) (.cutX (.price 1321 2071) (.price 1258 2118))) (.cutZ (.cutX (.price 1395 1908) (.price 1336 1946)) (.cutX (.price 1386 1935) (.price 1325 1978)))) (.cutY (.cutZ (.cutX (.price 1215 2124) (.price 1152 2173)) (.cutX (.price 1194 2170) (.cutY (.price 1088 2227) (.price 1128 2149)))) (.cutZ (.cutX (.price 1276 1986) (.price 1215 2029)) (.cutX (.price 1263 2023) (.cutY (.price 1164 2073) (.price 1199 2001)))))))) (.cutZ (.cutY (.cutX (.price 1459 1755) (.price 1354 1804)) (.cutX (.price 1497 1641) (.price 1392 1685))) (.cutY (.cutZ (.cutX (.price 1457 1795) (.cutX (.price 1346 1827) (.price 1289 1861))) (.cutX (.cutZ (.cutX (.price 1454 1783) (.price 1395 1818)) (.cutX (.price 1453 1804) (.price 1393 1844))) (.cutZ (.cutX (.price 1336 1855) (.price 1276 1894)) (.cutX (.price 1332 1886) (.cutY (.price 1234 1930) (.price 1269 1862)))))) (.cutZ (.cutX (.price 1509 1675) (.cutY (.price 1372 1735) (.price 1397 1673))) (.cutX (.cutY (.price 1490 1714) (.price 1523 1650)) (.cutY (.cutZ (.price 1366 1763) (.cutX (.price 1366 1753) (.price 1304 1794))) (.cutZ (.price 1396 1699) (.cutX (.price 1399 1688) (.price 1338 1727))))))))) (.cutY (.cutZ (.cutX (.cutY (.cutZ (.price 1188 2045) (.cutX (.price 1163 2087) (.price 1104 2127))) (.cutZ (.price 1211 1918) (.cutX (.price 1198 1956) (.price 1140 1990)))) (.cutY (.cutZ (.cutX (.price 1072 2079) (.price 1011 2118)) (.cutX (.cutY (.price 1021 2173) (.price 1043 2100)) (.cutY (.price 956 2227) (.price 979 2149)))) (.cutZ (.price 1097 1978) (.cutX (.price 1080 2029) (.price 1019 2073))))) (.cutX (.cutZ (.cutY (.cutX (.cutY (.price 1104 2175) (.price 1131 2102)) (.cutY (.price 1039 2229) (.price 1068 2152))) (.cutX (.price 1179 2032) (.cutY (.price 1094 2078) (.price 1118 2007)))) (.cutY (.cutZ (.cutX (.cutY (.price 1051 2228) (.price 1087 2151)) (.cutY (.price 981 2291) (.price 1019 2209))) (.cutX (.cutY (.price 1018 2291) (.price 1059 2208)) (.cutY (.cutX (.price 944 2327) (.price 906 2366)) (.price 988 2276)))) (.cutZ (.cutX (.cutY (.price 1120 2077) (.price 1152 2005)) (.cutY (.price 1055 2130) (.price 1087 2055))) (.cutX (.cutY (.price 1098 2129) (.price 1134 2053)) (.cutY (.price 1029 2191) (.price 1066 2110)))))) (.cutZ (.cutY (.cutX (.cutY (.cutZ (.price 973 2228) (.price 943 2291)) (.price 1003 2209)) (.cutY (.cutZ (.price 903 2291) (.cutX (.price 870 2327) (.price 831 2366))) (.cutZ (.price 935 2208) (.cutX (.price 907 2241) (.price 871 2276))))) (.cutX (.cutY (.price 1031 2130) (.price 1056 2055)) (.cutY (.cutZ (.price 964 2129) (.price 941 2191)) (.price 991 2110)))) (.cutY (.cutX (.cutZ (.cutY (.cutX (.price 908 2327) (.price 870 2365)) (.cutX (.price 949 2241) (.price 912 2275))) (.cutY (.cutX (.price 866 2409) (.cutZ (.price 825 2408) .reject)) (.cutX (.price 914 2313) (.price 875 2355)))) (.cutZ (.cutY (.cutX (.price 830 2408) (.cutZ (.price 789 2409) .reject)) (.cutX (.price 874 2313) (.price 835 2355))) (.cutY .reject (.cutX (.cutY (.price 809 2400) (.price 834 2350)) (.cutY (.cutZ (.price 766 2400) .reject) (.price 792 2398)))))) (.cutX (.cutZ (.cutY (.price 986 2191) (.price 1020 2111)) (.cutY (.cutX (.price 957 2225) (.price 919 2262)) (.cutX (.price 996 2141) (.price 960 2175)))) (.cutZ (.cutY (.cutX (.price 914 2225) (.price 876 2262)) (.cutX (.price 950 2142) (.price 914 2175))) (.cutY (.cutX (.cutZ (.price 881 2262) (.price 861 2302)) (.cutZ (.price 841 2302) (.cutY (.price 794 2347) (.price 820 2298)))) (.cutX (.price 923 2211) (.cutY (.price 863 2251) (.price 884 2206)))))))))) (.cutZ (.cutX (.cutY (.cutZ (.price 1238 1795) (.price 1237 1861)) (.price 1285 1735)) (.cutY (.cutZ (.price 1125 1844) (.cutX (.price 1121 1894) (.price 1061 1930))) (.cutZ (.price 1155 1714) (.cutX (.price 1164 1763) (.price 1104 1794))))) (.cutX (.cutY (.cutZ (.cutX (.price 1231 1897) (.price 1172 1937)) (.cutZ (.cutX (.price 1215 1936) (.cutY (.price 1119 1982) (.price 1152 1911))) (.cutX (.cutY (.price 1169 1979) (.price 1206 1907)) (.cutY (.price 1103 2032) (.price 1141 1958))))) (.cutZ (.cutY (.price 1258 1803) (.price 1283 1737)) (.cutY (.cutZ (.cutX (.price 1246 1801) (.price 1184 1842)) (.cutX (.price 1241 1837) (.price 1177 1885))) (.cutZ (.cutX (.price 1276 1735) (.price 1214 1773)) (.cutX (.price 1275 1768) (.price 1212 1813)))))) (.cutY (.cutZ (.cutX (.cutY (.price 1082 1982) (.price 1111 1911)) (.cutY (.price 1018 2032) (.price 1048 1958))) (.cutX (.cutZ (.cutY (.price 1053 2034) (.price 1088 1959)) (.cutY (.cutX (.price 1035 2062) (.price 999 2093)) (.cutX (.price 1074 1985) (.price 1039 2013)))) (.cutZ (.cutY (.cutX (.price 985 2062) (.price 950 2093)) (.price 1021 2013)) (.cutY (.cutX (.price 963 2126) (.cutZ (.price 925 2126) (.price 911 2162))) (.cutX (.price 1004 2044) (.cutY (.price 947 2077) (.price 967 2035))))))) (.cutZ (.cutX (.cutY (.price 1139 1842) (.price 1165 1773)) (.cutY (.price 1077 1885) (.price 1103 1813))) (.cutX (.cutY (.cutZ (.price 1120 1886) (.cutX (.price 1111 1910) (.price 1077 1936))) (.cutZ (.price 1151 1815) (.cutX (.price 1146 1837) (.price 1113 1862)))) (.cutY (.cutZ (.price 1054 1936) (.cutX (.price 1042 1965) (.price 1007 1995))) (.cutZ (.price 1086 1862) (.cutX (.price 1079 1888) (.price 1044 1916)))))))))))) (.cutZ (.cutX (.cutY (.cutZ (.price 1426 1426) (.cutZ (.price 1459 1459) (.cutX (.price 1497 1479) (.price 1392 1494)))) (.price 1528 1286)) (.cutY (.cutZ (.price 1211 1409) (.cutX (.price 1286 1509) (.price 1175 1523))) (.price 1305 1305))) (.cutX (.cutY (.cutZ (.cutX (.cutY (.price 1534 1534) (.price 1572 1429)) (.cutY (.price 1429 1572) (.price 1464 1464))) (.cutZ (.cutX (.cutY (.price 1559 1559) (.cutX (.price 1611 1422) (.price 1554 1446))) (.cutY (.cutX (.price 1448 1585) (.price 1392 1611)) (.cutX (.price 1498 1471) (.price 1440 1496)))) (.cutX (.cutY (.cutZ (.cutX (.price 1572 1542) (.price 1514 1572)) (.cutX (.price 1587 1553) (.price 1527 1587))) (.cutZ (.cutX (.price 1635 1425) (.price 1574 1454)) (.cutX (.cutY (.price 1623 1432) (.price 1660 1371)) (.cutY (.price 1560 1465) (.price 1595 1404))))) (.cutY (.cutZ (.cutX (.price 1455 1602) (.price 1396 1635)) (.cutX (.cutY (.price 1432 1623) (.price 1465 1560)) (.cutY (.price 1371 1660) (.price 1404 1595)))) (.cutZ (.cutX (.price 1514 1483) (.price 1454 1512)) (.cutX (.cutY (.price 1499 1499) (.price 1532 1436)) (.cutY (.price 1436 1532) (.price 1469 1469)))))))) (.cutZ (.cutY (.cutX (.price 1611 1321) (.price 1500 1355)) (.cutX (.price 1660 1211) (.price 1538 1243))) (.cutY (.cutZ (.cutX (.cutX (.price 1672 1308) (.price 1607 1332)) (.cutX (.price 1549 1355) (.price 1490 1379))) (.cutX (.cutZ (.cutX (.price 1706 1305) (.price 1639 1333)) (.cutX (.cutY (.price 1700 1309) (.price 1742 1245)) (.cutY (.price 1632 1341) (.price 1672 1278)))) (.cutZ (.cutX (.price 1574 1362) (.price 1513 1390)) (.cutX (.cutY (.price 1567 1374) (.price 1603 1310)) (.cutY (.price 1503 1406) (.price 1538 1342)))))) (.cutZ (.cutX (.cutY (.price 1706 1218) (.price 1742 1157)) (.cutY (.price 1574 1265) (.price 1603 1204))) (.cutX (.cutY (.cutZ (.cutX (.price 1745 1181) (.price 1675 1209)) (.cutX (.price 1788 1180) (.price 1715 1213))) (.cutZ (.cutX (.price 1788 1116) (.price 1715 1145)) (.cutX (.cutY (.price 1812 1113) (.price 1838 1079)) (.cutX (.price 1762 1127) (.price 1724 1143))))) (.cutY (.cutZ (.cutX (.price 1606 1237) (.price 1541 1264)) (.cutX (.price 1643 1245) (.price 1574 1277))) (.cutZ (.cutX (.price 1643 1172) (.price 1574 1199)) (.cutX (.cutY (.price 1665 1179) (.price 1687 1145)) (.price 1612 1210))))))))) (.cutY (.cutZ (.cutX (.cutY (.price 1321 1611) (.price 1355 1500)) (.cutY (.price 1211 1660) (.price 1243 1538))) (.cutX (.cutZ (.cutY (.cutX (.price 1335 1641) (.price 1277 1672)) (.cutX (.price 1383 1521) (.price 1324 1547))) (.cutY (.cutZ (.cutX (.price 1336 1669) (.cutY (.price 1243 1706) (.price 1272 1639))) (.cutX (.cutY (.price 1309 1700) (.price 1341 1632)) (.cutY (.price 1245 1742) (.price 1278 1672)))) (.cutZ (.cutX (.price 1393 1543) (.cutY (.price 1300 1574) (.price 1327 1510))) (.cutX (.cutY (.price 1374 1567) (.price 1406 1503)) (.cutY (.price 1310 1603) (.price 1342 1538)))))) (.cutZ (.cutY (.cutX (.price 1218 1706) (.cutY (.price 1128 1742) (.price 1152 1672))) (.cutX (.price 1265 1574) (.price 1204 1603))) (.cutY (.cutX (.cutZ (.cutY (.price 1181 1745) (.price 1209 1675)) (.cutY (.cutX (.price 1180 1765) (.price 1147 1788)) (.price 1213 1715))) (.cutZ (.cutY (.price 1116 1788) (.price 1145 1715)) (.cutY (.cutX (.price 1113 1812) (.price 1079 1838)) (.cutX (.price 1146 1738) (.price 1112 1762))))) (.cutX (.cutZ (.cutY (.price 1237 1606) (.price 1264 1541)) (.cutY (.price 1245 1643) (.price 1277 1574))) (.cutZ (.cutY (.price 1172 1643) (.price 1199 1574)) (.cutY (.cutX (.price 1179 1665) (.price 1145 1687)) (.cutX (.price 1210 1592) (.price 1176 1612))))))))) (.cutZ (.cutX (.cutY (.price 1388 1388) (.price 1420 1273)) (.cutY (.price 1273 1420) (.price 1300 1300))) (.cutX (.cutY (.cutZ (.cutX (.price 1430 1403) (.price 1371 1426)) (.cutZ (.cutX (.cutY (.price 1418 1418) (.price 1447 1355)) (.cutY (.price 1355 1447) (.price 1382 1382))) (.cutX (.cutY (.price 1439 1439) (.price 1472 1374)) (.cutY (.price 1374 1472) (.price 1406 1406))))) (.cutZ (.cutY (.price 1450 1310) (.price 1475 1248)) (.cutY (.cutZ (.cutX (.price 1476 1291) (.price 1410 1317)) (.cutX (.price 1507 1308) (.price 1439 1339))) (.cutZ (.cutX (.price 1507 1225) (.price 1439 1251)) (.cutX (.price 1543 1240) (.price 1473 1271)))))) (.cutY (.cutZ (.cutX (.price 1310 1450) (.price 1248 1475)) (.cutX (.cutZ (.cutY (.price 1291 1476) (.price 1317 1410)) (.cutY (.price 1308 1507) (.price 1339 1439))) (.cutZ (.cutY (.price 1225 1507) (.price 1251 1439)) (.cutY (.cutX (.price 1240 1523) (.price 1206 1541)) (.price 1271 1473))))) (.cutZ (.cutX (.price 1354 1324) (.price 1290 1345)) (.cutX (.cutY (.cutZ (.price 1344 1344) (.price 1371 1371)) (.cutZ (.price 1371 1276) (.price 1403 1301))) (.cutY (.cutZ (.price 1276 1371) (.price 1301 1403)) (.cutZ (.price 1301 1301) (.price 1332 1332)))))))))))))
#time theorem ok0 : check18 witness0 .first left18 right18 left18 right18 left18 right18 = true := by decide +kernel
end Thomson.Graph18

/- Source: Closed18.lean -/

namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real

set_option maxHeartbeats 2000000

private theorem inside {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j : Fin 11} (h : i ≠ j) (hl : 2*h18-1 ≤ dot (p i) (p j)) :
    Inside left18 right18 (dot (p i) (p j)) := by
  have hc : dot (p i) (p j) ≤ 5667263/10000000 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hp.2.2.2.2.2.1 i j h
    · rw [dot_comm']; exact hp.2.2.2.2.2.1 j i h
  unfold h18 at hl
  unfold Inside
  norm_num [left18,right18]
  constructor <;> linarith only [hc,hl]

private theorem θ_eq (p : Configuration 11) (i a b : Fin 11) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) =
      arccos (cosGap p i a b) := by
  unfold θ cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

theorem bounds18 : SevenBounds := by
  intro p fs hp face hf i j k hi hj hk hij hik hjk
  obtain ⟨ha,hg⟩ := face_bounds hp hf hj hk hi
  have hX := inside hp hjk ha
  have hY := inside hp hik (face_bounds hp hf hi hk hj).1
  have hZ := inside hp hij (face_bounds hp hf hi hj hk).1
  rw [dot_comm' (p j) (p i), dot_comm' (p k) (p i)] at hg
  have hg' : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    convert hg using 1
    unfold shifted
    ring
  have a := check_sound witness0 hX hY hZ hg' ok0
  have b := check_sound witness1 hX hY hZ hg' ok1
  have c := check_sound witness2 hX hY hZ hg' ok2
  have hji := θ_eq p j i k
  rw [dot_comm' (p j) (p i)] at hji
  simp only [Holds, hji, θ_eq p i j k] at a b c
  exact ⟨a,b,c⟩

theorem seven_closed (g : ℕ) (hg : g ∈ [0,18,20,45,78,79,101]) (p : Configuration 11)
    (h : Registered.Cell g p) : False :=
  seven g hg p h bounds18

end Thomson.Graph18
#print axioms Thomson.Graph18.seven_closed

/- Source: Residual18.lean -/

/-! The target below is the graphs field of ExteriorReceipts.
The 37 remaining obligations are parameters, never opaque assumptions. -/
namespace Thomson.Graph18
open Thomson.DelaunayHandoff

def remaining : Finset ℕ := degreeSixIds.toFinset \ {0,18,20,45,78,79,101}

theorem countRemaining : remaining.card = 37 := by decide +kernel

def GraphObligations (ids : Finset ℕ) : Prop :=
  ∀ g ∈ ids, ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
    Registered.Cell g p → False

theorem assemble37 (rest : GraphObligations remaining) :
    ∀ g ∈ degreeSixIds.toFinset, ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
      Registered.Cell g p → False := by
  intro g hg p hp he hc
  by_cases h : g ∈ [0,18,20,45,78,79,101]
  · exact seven_closed g h p hc
  · apply rest g _ p hp he hc
    exact Finset.mem_sdiff.mpr ⟨hg, by simpa using h⟩

end Thomson.Graph18
#print axioms Thomson.Graph18.assemble37
