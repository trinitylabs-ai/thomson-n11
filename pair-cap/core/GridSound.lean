import GridPoly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Thomson.GridPoly
noncomputable section

def val : Poly → ℝ → ℝ
  | [], _ => 0
  | c::p, x => (c:ℝ) + x * val p x

theorem val_add : ∀ (p q : Poly) (x : ℝ),
    val (add p q) x = val p x + val q x
  | [], q, x => by simp [add,val]
  | a::p, [], x => by simp [add,val]
  | a::p, b::q, x => by
    simp only [add,val,val_add p q x,Int.cast_add]
    ring

theorem val_scale (a : Int) : ∀ (p : Poly) (x : ℝ),
    val (scale a p) x = (a:ℝ) * val p x
  | [], x => by simp [scale,val]
  | b::p, x => by
    change val (a*b :: scale a p) x = _
    rw [val,val,val_scale a p x,Int.cast_mul]
    ring

theorem val_mul : ∀ (p q : Poly) (x : ℝ),
    val (mul p q) x = val p x * val q x
  | [], q, x => by simp [mul,val]
  | a::p, q, x => by
    simp only [mul,val_add,val_scale,val,val_mul p q x,Int.cast_zero]
    ring

theorem val_shift (a : Int) : ∀ (p : Poly) (x : ℝ),
    val (shift a p) (x-a) = val p x
  | [], x => rfl
  | c::p, x => by
    simp only [shift,val_add,val_scale,val,val_shift a p x,Int.cast_zero]
    ring

theorem horner_bound (w : Int) (p : Poly) (x : ℝ) (hx : 0 ≤ x) (hw : x ≤ w) :
    (floorOn w p:ℝ) ≤ val p x := by
  induction p with
  | nil => simp [floorOn,val]
  | cons c p ih =>
    rw [floorOn,Int.cast_add,Int.cast_mul,val]
    apply add_le_add le_rfl
    calc
      _ ≤ x * ((min 0 (floorOn w p) : Int):ℝ) := by
        exact mul_le_mul_of_nonpos_right hw (by exact_mod_cast min_le_left (0:Int) (floorOn w p))
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Int.cast_le.mpr (min_le_right _ _)).trans ih) hx

theorem check_sound (p : Poly) (a b : Int) (hc : check p a b = true)
    (x : ℝ) (ha : (a:ℝ) ≤ x) (hb : x ≤ b) : 0 ≤ val p x := by
  have h := (of_decide_eq_true hc : a ≤ b ∧ 0 ≤ floorOn (b-a) (shift a p)).2
  have hh := horner_bound (b-a) (shift a p) (x-a) (sub_nonneg.mpr ha)
    (by rw [Int.cast_sub]; exact sub_le_sub hb le_rfl)
  rw [val_shift] at hh
  exact le_trans (by exact_mod_cast h) hh

theorem chain_sound (p : Poly) (hi : Int) (lo : Int) (bs : List Int)
    (hc : chain p hi lo bs = true) (x : ℝ) (ha : (lo:ℝ) ≤ x) (hb : x < hi) :
    0 ≤ val p x := by
  induction bs generalizing lo with
  | nil =>
    have h := (of_decide_eq_true hc : hi ≤ lo)
    exact False.elim ((not_lt.mpr (Int.cast_le.mpr h)) (lt_of_le_of_lt ha hb))
  | cons b bs ih =>
    rw [chain,Bool.and_eq_true] at hc
    rcases le_total x (b:ℝ) with h|h
    · exact check_sound p lo b hc.1 x ha h
    · exact ih b hc.2 h

/-- Closed intervals require one actual checked piece even for a singleton. -/
theorem chain_closed (p : Poly) (hi lo : Int) (bs : List Int)
    (hc : chain p hi lo bs = true) (x : ℝ) (ha : (lo:ℝ) < x) (hb : x ≤ hi) :
    0 ≤ val p x := by
  induction bs generalizing lo with
  | nil =>
    have h := (of_decide_eq_true hc : hi ≤ lo)
    exact False.elim ((not_lt.mpr (Int.cast_le.mpr h)) (lt_of_lt_of_le ha hb))
  | cons b bs ih =>
    rw [chain,Bool.and_eq_true] at hc
    rcases le_or_gt x (b:ℝ) with h|h
    · exact check_sound p lo b hc.1 x ha.le h
    · exact ih b hc.2 h

def ev (p : Form) (x : ℝ) := val p.num x / (den p:ℝ)

theorem den_pos (p : Form) : (0:ℝ) < den p := by unfold den; positivity
theorem den_prod (p q : Form) : den (prod p q) = den p * den q :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
theorem den_plus (p q : Form) : den (plus p q) = den p * den q := den_prod p q

theorem ev_plus (p q : Form) (x : ℝ) : ev (plus p q) x = ev p x + ev q x := by
  unfold ev
  rw [den_plus,Nat.cast_mul,div_add_div _ _ (den_pos p).ne' (den_pos q).ne']
  simp only [plus,val_add,val_scale,Int.cast_natCast]
  ring

theorem ev_prod (p q : Form) (x : ℝ) : ev (prod p q) x = ev p x * ev q x := by
  unfold ev
  rw [den_prod,Nat.cast_mul,div_mul_div_comm]
  rw [show (prod p q).num = mul p.num q.num from rfl,val_mul]

theorem ev_neg (p : Form) (x : ℝ) : ev (neg p) x = -ev p x := by
  simp [ev,neg,den,val_scale,neg_div]

theorem ev_minus (p q : Form) (x : ℝ) : ev (minus p q) x = ev p x - ev q x := by
  rw [minus,ev_plus,ev_neg,sub_eq_add_neg]

theorem ev_sq (p : Form) (x : ℝ) : ev (sq p) x = ev p x ^ 2 := by
  rw [sq,ev_prod,pow_two]
theorem ev_cube (p : Form) (x : ℝ) : ev (cube p) x = ev p x ^ 3 := by
  rw [cube,ev_prod,ev_sq];ring

theorem ev_c (n : Int) (d : Nat) (hd : 0 < d) (x : ℝ) : ev (C n d) x = n / (d:ℝ) := by
  simp [ev,den,C,val,Nat.sub_add_cancel hd]
theorem ev_x (d : Nat) (hd : 0 < d) (x : ℝ) : ev (X d) x = x / (d:ℝ) := by
  simp [ev,den,X,val,Nat.sub_add_cancel hd]

theorem ev_apply (p : Form) (cs : Poly) (x : ℝ) :
    ev (applyInt p cs) x = val cs (ev p x) := by
  induction cs with
  | nil => rw [applyInt,ev_c _ _ (by decide),val];norm_num
  | cons c cs ih =>
    rw [applyInt,ev_plus,ev_prod,ev_c _ _ (by decide),ih,val]
    norm_num

theorem ev_frac (cs : Poly) (d : Nat) (hd : 0 < d) (p : Form) (x : ℝ) :
    ev (atFrac cs d p) x = val cs (ev p x) / (d:ℝ) := by
  rw [atFrac,ev_prod,ev_c _ _ hd,ev_apply,Int.cast_one]
  ring

theorem scaled_sound (p : Form) (f : Int) (q : Poly) (hs : scaled p f q = true)
    (x : ℝ) (h : 0 ≤ val q x) : 0 ≤ ev p x := by
  rw [scaled,Bool.and_eq_true] at hs
  have hf : 0 < f := of_decide_eq_true hs.1
  unfold ev
  rw [eq_of_beq hs.2,val_scale]
  exact div_nonneg (mul_nonneg (by exact_mod_cast hf.le) h) (den_pos _).le
end
end Thomson.GridPoly
#print axioms Thomson.GridPoly.scaled_sound
#print axioms Thomson.GridPoly.chain_closed
