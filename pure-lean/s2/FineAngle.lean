import QuickRoot
import JoinedFace
/- 18-bit angular grid, 14 outward integer doublings at scale 2^128.
   Shared by every graph. Bounds on each witness are established in this file. -/
namespace Thomson.Graph18.Joined.Fine
namespace AngInt

def S : Int := 2^128

def seed (k : Nat) : Int := S - (k : Int)^2 * 2^63

def lower (k : Nat) : Nat → Int
  | 0 => seed k
  | n+1 => (2 * (max 0 (lower k n))^2) / S - S

def upper (k : Nat) : Nat → Int
  | 0 => seed k + (k : Int)^4
  | n+1 => -((-(2 * (upper k n)^2)) / S) - S

end AngInt

def cosLo (k : Nat) : Int := AngInt.lower k 14 / 2^56
def cosHi (k : Nat) : Int := -((-AngInt.upper k 14) / 2^56)
end Thomson.Graph18.Joined.Fine

/- Source: Ang18.lean -/

/-! Q72 cosine and angle comparisons with integer witnesses. The initial
angle k / 2^32 has a fourth-order error of at most k^4 / 2^128. Each
doubling starts on [0,π/2], including the one producing a negative cosine. -/
namespace Thomson.Graph18.Joined.Fine
open Real
set_option maxHeartbeats 1800000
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

theorem start_bounds {k : ℕ} (hk : k ≤ 823549) :
    (seed k : ℝ) ≤ cos ((k:ℝ) / 2^32) * S ∧
    cos ((k:ℝ) / 2^32) * S ≤ (seed k : ℝ) + (k:ℝ)^4 := by
  let x := (k:ℝ) / 2^32
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : |x| ≤ 1 := by
    have hb : (k:ℝ) ≤ 823549 := by exact_mod_cast hk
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

theorem rad_le {k : ℕ} (hk : k ≤ 823549) : (k:ℝ) / 262144 ≤ π := by
  have hb : (k:ℝ) ≤ 823549 := by exact_mod_cast hk
  linarith only [hb,Real.pi_gt_d6]

theorem scaled {k : ℕ} (hk : k ≤ 823549) (n : ℕ) (hn : n ≤ 14) :
    (lower k n:ℝ) ≤ cos ((k:ℝ) / 2^32 * 2^n) * S ∧
    cos ((k:ℝ) / 2^32 * 2^n) * S ≤ (upper k n:ℝ) := by
  induction n with
  | zero =>
    simpa only [lower,upper,pow_zero,mul_one,Int.cast_add,Int.cast_pow,Int.cast_natCast]
      using start_bounds hk
  | succ n ih =>
    have hi := ih (Nat.le_of_succ_le hn)
    have hpow : (2:ℝ)^n ≤ 2^13 :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le_succ hn)
    have harg : (k:ℝ) / 2^32 * 2^n ≤ π/2 := by
      have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (k:ℝ) / 2^32 by positivity)
      linarith only [hh,rad_le hk]
    have hneg : -(π/2) ≤ (k:ℝ) / 2^32 * 2^n :=
      (neg_nonpos.mpr (by positivity)).trans (by positivity)
    rw [lower,upper,show (k:ℝ)/2^32 * 2^(n+1) = 2*((k:ℝ)/2^32 * 2^n) by ring]
    exact step (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hneg harg) hi.1 hi.2

end AngInt

open AngInt

theorem cos_bounds {k : ℕ} (hk : k ≤ 823549) :
    (cosLo k : ℝ) / 2^72 ≤ cos ((k:ℝ)/262144) ∧ cos ((k:ℝ)/262144) ≤ (cosHi k:ℝ) / 2^72 := by
  have hs := scaled hk 14 (le_refl _)
  rw [show (k:ℝ)/2^32 * 2^14 = (k:ℝ)/262144 by ring] at hs
  have hl := (floor_mul (lower k 14) (show (2:ℤ)^56 ≠ 0 by norm_num)).trans hs.1
  have hu := hs.2.trans (ceil_mul (upper k 14) (show (2:ℤ)^56 ≠ 0 by norm_num))
  rw [← cosLo] at hl
  rw [← cosHi] at hu
  simp only [AngInt.S,Int.cast_pow,Int.cast_ofNat] at hl hu
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
    linarith only [hl]
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
    linarith only [hu]

theorem angle_lower {k : ℕ} (hk : k ≤ 823549) {z : ℝ} (h : z ≤ (cosLo k:ℝ) / 2^72) :
    (k:ℝ)/262144 ≤ Real.arccos z := by
  have hh := Real.arccos_le_arccos (h.trans (cos_bounds hk).1)
  rwa [Real.arccos_cos (x := (k:ℝ)/262144) (by positivity) (rad_le hk)] at hh

theorem angle_upper {k : ℕ} (hk : k ≤ 823549) {z : ℝ} (h : (cosHi k:ℝ) / 2^72 ≤ z) :
    Real.arccos z ≤ (k:ℝ)/262144 := by
  have hh := Real.arccos_le_arccos ((cos_bounds hk).2.trans h)
  rwa [Real.arccos_cos (x := (k:ℝ)/262144) (by positivity) (rad_le hk)] at hh

end Thomson.Graph18.Joined.Fine

#print axioms Thomson.Graph18.Joined.Fine.cos_bounds
#print axioms Thomson.Graph18.Joined.Fine.angle_lower
#print axioms Thomson.Graph18.Joined.Fine.angle_upper

/- Source: Acos18Int.lean -/

namespace Thomson.Graph18.Joined.Fine

def aok (n ld ud : Int) (k : Nat) : Bool :=
  decide (k ≤ 823549) &&
    (let c := cosHi k
     if 0 ≤ c then decide (0 ≤ n ∧ c^2 * ud ≤ n^2 * (2^72)^2)
     else decide (0 ≤ n ∨ n^2 * (2^72)^2 ≤ c^2 * ld))

end Thomson.Graph18.Joined.Fine

/- Source: Acos18.lean -/

namespace Thomson.Graph18.Joined.Fine
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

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
    Real.arccos (t / d) ≤ (k:ℝ)/262144 := by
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

end Thomson.Graph18.Joined.Fine
#print axioms Thomson.Graph18.Joined.Fine.aok_sound
namespace Thomson.Graph18.Joined.Fine
open Real Thomson.Graph18.Fixed
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
def goodA (a c d e f : ℤ) (k : ℕ) : Bool :=
  decide (0 < rlo c d) && decide (0 < rlo e f) &&
  aok (num a c d e f) (rlo c d * rlo e f) (rhi c d * rhi e f) k

section
variable {a b c d e f : ℤ} {x y z : ℝ} {k : ℕ}
theorem angle_le (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (ha : goodA a c d e f k = true) : θ x y z ≤ (k:ℝ)/262144 := by
  simp only [goodA, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hc,he⟩,ak⟩ := ha
  obtain ⟨hd,hn,hl,hu⟩ := dot_bounds hx hy hz hc he
  exact aok_sound ak hd hn hl hu

def checkAngle (p a b c d e f : ℤ) (k : ℕ) : Bool :=
  if p = 0 then true
  else if p < 0 then goodA (-b) (-d) (-c) e f k
  else goodA a c d e f k

private theorem reflect (h : Inside a b x) : Inside (-b) (-a) (-x) := by
  unfold Inside at *
  push_cast
  constructor <;> linarith

theorem fee_upper (s : ℤ) (hx : Inside a b x) (hy : Inside c d y) (hz : Inside e f z)
    (h : checkAngle s a b c d e f k = true) :
    Linear.fee s (θ x y z) ≤ |(s:ℝ)| *((k:ℝ)/262144) := by
  by_cases h0 : s = 0
  · simp [h0,Linear.fee]
  by_cases hn : s < 0
  · simp only [checkAngle,if_neg h0,if_pos hn] at h
    have h' := angle_le (reflect hx) (reflect hy) hz h
    rw [Linear.complement] at h'
    have hn' : (s:ℝ) < 0 := by exact_mod_cast hn
    rw [Linear.fee,if_pos hn,abs_of_neg hn']
    exact mul_le_mul_of_nonneg_left h' (neg_nonneg.mpr hn'.le)
  · simp only [checkAngle,if_neg h0,if_neg hn] at h
    have hp : 0 ≤ (s:ℝ) := by exact_mod_cast (le_of_not_gt hn)
    rw [Linear.fee,if_neg hn,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (angle_le hx hy hz h) hp

end
section
variable {X Y Z : I} {x y z : ℝ} {p : Price}
def base (a : ℤ) (k : ℕ) := fract (max 0 a*823549 - |a| *(k:ℤ)) 262144
theorem base_lower {a : ℤ} {k : ℕ} (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (h : checkAngle (-a) X.a X.b Y.a Y.b Z.a Z.b k = true) :
    atQ (base a k).a ≤ a*θ x y z := by
  have hb := lower (frac_ok (a := max 0 a*823549 - |a| *(k:ℤ)) (b := 262144) (by decide))
  apply hb.trans
  have hu := fee_upper (-a) hx hy hz h
  have hpi : (823549:ℝ)/262144 ≤ π := by linarith only [Real.pi_gt_d6]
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
def angleCheck (a i j k : ℤ) (s : ℕ) := checkAngle (-a) i i j j k k s

open Thomson.Graph18.Joined.Fast Thomson.Graph18.FaceMVT Set
def test (p : Price) (X Y Z : I) (m i j k : ℤ) (s t r : ℕ) : Bool :=
  decide (X.a ≤ i ∧ i ≤ X.b) && decide (Y.a ≤ j ∧ j ≤ Y.b) && decide (Z.a ≤ k ∧ k ≤ Z.b) &&
  decide (if p.rim then 0 ≤ m else m ≤ 0) &&
  readyF X Y Z && readyF Y X Z && readyF Z X Y &&
  angleCheck p.a i j k s && angleCheck p.b j i k t && angleCheck p.c k i j r &&
  decide (p.need*Q ≤ (base p.a s).a + (base p.b t).a + (base p.c r).a + (credit p m i j k).a +
      debitF p.a p.b p.c p.u m p.H X Y Z i +
      debitF p.b p.a p.c p.v m p.H Y X Z j +
      debitF p.c p.a p.b p.w m p.H Z X Y k)

private theorem num_pay {n a b c d e f g : ℤ} (h : n*Q ≤ a+b+c+d+e+f+g) :
    (n:ℝ) ≤ atQ a+atQ b+atQ c+atQ d+atQ e+atQ f+atQ g := by
  unfold atQ
  simp only [←add_div]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
  rw [←qeq]
  exact_mod_cast h

theorem price_ok (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (hp : p.ok x y z)
    {m i j k : ℤ} {s t r : ℕ} (hv : test p X Y Z m i j k s t r = true) : p.claim x y z := by
  simp only [test,Fast.ready_eq,Fast.debit_eq,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,hm⟩,rx⟩,ry⟩,rz⟩,hs⟩,ht⟩,hr⟩,ha⟩ := hv
  have hx0 : X.ok (atQ i) := base_ok hi
  have hy0 : Y.ok (atQ j) := base_ok hj
  have hz0 : Z.ok (atQ k) := base_ok hk
  have ha1 := base_lower (a:=p.a) (k:=s) (pt_ok i) (pt_ok j) (pt_ok k) hs
  have ha2 := base_lower (a:=p.b) (k:=t) (pt_ok j) (pt_ok i) (pt_ok k) ht
  have ha3 := base_lower (a:=p.c) (k:=r) (pt_ok k) (pt_ok i) (pt_ok j) hr
  have center := add_le_add (add_le_add (add_le_add ha1 ha2) ha3) (credit_ok p m i j k)
  simp only [←add_assoc] at center
  apply expose hp hm
  refine (num_pay ha).trans ((add_le_add (add_le_add (add_le_add center (le_refl _)) (le_refl _)) (le_refl _)).trans ?_)
  apply price_mvt
  · intro a h
    have sx := segment hx0 hx h
    have sy := segment hy0 hy h
    have sz := segment hz0 hz h
    exact ⟨pos (unit_ok sx) rx.1,pos (unit_ok sy) ry.1,pos (unit_ok sz) rz.1,pos (det_ok sx sy sz) rx.2.1⟩
  · intro a h
    have sx := segment hx0 hx h
    have sy := segment hy0 hy h
    have sz := segment hz0 hz h
    exact ⟨debit_ok _ _ _ _ _ (height_ok p) sx sy sz rx hx i,
      debit_ok _ _ _ _ _ (height_ok p) sy sx sz ry hy j,
      debit_ok _ _ _ _ _ (height_ok p) sz sx sy rz hz k⟩

end
open Thomson.Price13.Poly
def replay (q : Price) (X Y Z : I) (a b c : Bank) : Trace → Bool
  | .cut => decide ((shift q.H X Y Z).b < 0)
  | .pay m i j k s t r =>
    match a.item,b.item,c.item with
    | some u,some v,some w => test (adjusted q u v w) X Y Z m i j k s t r
    | _,_,_ => false
  | .x u v => replay q (lo X) Y Z a.l b c u && replay q (hi X) Y Z a.r b c v
  | .y u v => replay q X (lo Y) Z a b.l c u && replay q X (hi Y) Z a b.r c v
  | .z u v => replay q X Y (lo Z) a b c.l u && replay q X Y (hi Z) a b c.r v

theorem replay_ok {q : Price} {X Y Z : I} {x y z : ℝ} {p r s : P} {a b c : Bank}
    (t : Trace) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z)
    (hp : 0 ≤ shifted q.h x y z) (hn : q.rim = false)
    (va : Bank.valid p X a = true) (vb : Bank.valid r Y b = true)
    (vc : Bank.valid s Z c = true) (ok : replay q X Y Z a b c t = true) :
    supports q p r s x y z := by
  induction t generalizing X Y Z a b c with
  | cut =>
    have dh := shift_ok (height_ok q) hx hy hz
    rw [replay,decide_eq_true_eq] at ok
    have bad : (((shift q.H X Y Z).b:ℤ):ℝ) < 0 := by exact_mod_cast ok
    exact (not_lt_of_ge (mul_nonneg hp (by positivity : (0:ℝ) ≤ 2^72)) (dh.2.trans_lt bad)).elim
  | pay m i j k l n f =>
    rw [replay] at ok
    cases ea : a.item with
    | none => simp [ea] at ok
    | some u =>
      cases eb : b.item with
      | none => simp [ea,eb] at ok
      | some v =>
        cases ec : c.item with
        | none => simp [ea,eb,ec] at ok
        | some w =>
          simp only [ea,eb,ec] at ok
          have hh : (adjusted q u v w).ok x y z := by
            change q.ok x y z
            simpa only [Price.ok,hn,Bool.false_eq_true,if_false] using hp
          have pay := price_ok hx hy hz hh ok
          simp only [Price.claim,adjusted,Int.cast_sub,Int.cast_add] at pay
          unfold supports
          linarith only [pay,item_ok va ea hx,item_ok vb eb hy,item_ok vc ec hz]
  | x _ _ ih jh =>
    rw [replay,Bool.and_eq_true] at ok
    exact (halves hx).elim
      (fun h => ih h hy hz (subbank va).2.1 vb vc ok.1)
      (fun h => jh h hy hz (subbank va).2.2 vb vc ok.2)
  | y _ _ ih jh =>
    rw [replay,Bool.and_eq_true] at ok
    exact (halves hy).elim
      (fun h => ih hx h hz va (subbank vb).2.1 vc ok.1)
      (fun h => jh hx h hz va (subbank vb).2.2 vc ok.2)
  | z _ _ ih jh =>
    rw [replay,Bool.and_eq_true] at ok
    exact (halves hz).elim
      (fun h => ih hx hy h va vb (subbank vc).2.1 ok.1)
      (fun h => jh hx hy h va vb (subbank vc).2.2 ok.2)
open Thomson.Graph18.EdgePrice Thomson.Price13.Poly
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13
open Thomson.Graph18.Fixed
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

private theorem vertex (p : Configuration 11) (i a b : Idx) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) = ang p i a b := by
  unfold θ ang cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

/-- A single checked trace can be applied to any number of physical
triangles, with freely permuted vertex indices and any physical chart. -/
theorem face {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {i j k : Idx} (e : tri fs i j k) {q : Price} {w : Trace} {a b c : I}
    {A B C : Bank} {u v r : P}
    (he : replay q a b c A B C w = true) (hq : q.rim = false)
    (va : Bank.valid u a A = true) (vb : Bank.valid v b B = true) (vc : Bank.valid r c C = true)
    (hx : Bounds a (dot (p j) (p k))) (hy : Bounds b (dot (p i) (p k)))
    (hz : Bounds c (dot (p i) (p j))) :
    (q.need : ℝ) ≤ (q.a:ℝ)*ang p i j k + (q.b:ℝ)*ang p j i k + (q.c:ℝ)*ang p k i j +
      (q.u:ℝ)*dot (p j) (p k) + (q.v:ℝ)*dot (p i) (p k) + (q.w:ℝ)*dot (p i) (p j) +
      cutPay u (dot (p j) (p k)) + cutPay v (dot (p i) (p k)) + cutPay r (dot (p i) (p j)) := by
  obtain ⟨ij,ik,jk,-⟩ := e.info hp
  obtain ⟨t,ht,hi,hj,hk,-⟩ := e
  obtain ⟨l,hg⟩ := face_bounds hp ht hi hj hk
  have H : 0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
    unfold shifted at hg ⊢
    linear_combination hg
  have h := replay_ok w (q:=q) (X:=a) (Y:=b) (Z:=c)
    (x:=dot (p j) (p k)) (y:=dot (p i) (p k)) (z:=dot (p i) (p j))
    (axis (face_bounds hp ht hj hk hi).1 jk.2 hx)
    (axis (face_bounds hp ht hi hk hj).1 ik.2 hy) (axis l ij.2 hz)
    (by simpa [Price.h,hq] using H) hq va vb vc he
  have hj' := vertex p j i k
  have hk' := vertex p k i j
  rw [dot_comm' (p j) (p i)] at hj'
  rw [dot_comm' (p k) (p j),dot_comm' (p k) (p i)] at hk'
  unfold supports at h
  rw [vertex p i j k,hj',hk'] at h
  exact h

end Thomson.Graph18.Joined.Fine
#print axioms Thomson.Graph18.Joined.Fine.face
