import GraphSeven
namespace Thomson.Graph18.Fixed
open Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

structure I where
  a : ℤ
  b : ℤ

def Q : ℤ := 2^72
def I.ok (p : I) (x : ℝ) : Prop := Inside p.a p.b x
def nt (z : ℤ) : I := ⟨z*Q,z*Q⟩
def add (p q : I) : I := ⟨p.a+q.a,p.b+q.b⟩
def sub (p q : I) : I := ⟨p.a-q.b,p.b-q.a⟩
def down (u v : ℤ) := u / v
def up (u v : ℤ) := -((-u)/v)
def blend (p q : I) : I :=
  ⟨min (min (p.a*q.a) (p.a*q.b)) (min (p.b*q.a) (p.b*q.b)),
   max (max (p.a*q.a) (p.a*q.b)) (max (p.b*q.a) (p.b*q.b))⟩
def mul (p q : I) : I := ⟨down (blend p q).a Q,up (blend p q).b Q⟩
def inv (p : I) : I := ⟨down (Q*Q) p.b,up (Q*Q) p.a⟩
def root (p : I) : I := ⟨Nat.sqrt (p.a*Q).toNat, (Nat.sqrt (p.b*Q).toNat:ℤ)+1⟩
def fract (a b : ℤ) : I := ⟨down (a*Q) b, up (a*Q) b⟩
variable {p q : I} {x y : ℝ}

theorem qeq : (Q:ℝ) = 2^72 := by norm_num [Q]
theorem qp : (0:ℤ) < Q := by decide +kernel
theorem dp {a b : ℤ} (h : 0 < b) : (down a b:ℝ)*(b:ℝ) ≤ a := by
  unfold down; exact_mod_cast Int.ediv_mul_le a h.ne'
theorem upb {a b : ℤ} (h : 0 < b) : (a:ℝ) ≤ (up a b:ℝ)*(b:ℝ) := by
  have h1 := dp (a := -a) h
  simp only [down,Int.cast_neg] at h1
  simp only [up,Int.cast_neg,neg_mul]
  linarith

theorem nt_ok (z : ℤ) : (nt z).ok z := by simp [I.ok,Inside,nt,qeq]
theorem frac_ok {a b : ℤ} (hb : 0 < b) : (fract a b).ok ((a:ℝ)/b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold I.ok Inside fract
  rw [div_mul_eq_mul_div]
  constructor
  · exact (le_div_iff₀ hb').mpr (by simpa [qeq] using dp (a := a*Q) hb)
  · exact (div_le_iff₀ hb').mpr (by simpa [qeq] using upb (a := a*Q) hb)
theorem add_ok (hp : p.ok x) (hq : q.ok y) : (add p q).ok (x+y) := by
  unfold I.ok Inside add at *
  rw [add_mul]
  simpa only [Int.cast_add] using And.intro (add_le_add hp.1 hq.1) (add_le_add hp.2 hq.2)
theorem sub_ok (hp : p.ok x) (hq : q.ok y) : (sub p q).ok (x-y) := by
  unfold I.ok Inside sub at *
  rw [sub_mul]
  constructor <;> simp only [Int.cast_sub] <;> linarith

theorem span {a b u : ℝ} (h : a ≤ x ∧ x ≤ b) :
    min (u*a) (u*b) ≤ u*x ∧ u*x ≤ max (u*a) (u*b) := by
  rcases le_total 0 u with h0|h0
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h.1 h0),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 h0)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h.2 h0),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 h0)⟩

theorem blend_ok (hp : p.ok x) (hq : q.ok y) :
    ((blend p q).a:ℝ) ≤ x*2^72*(y*2^72) ∧ x*2^72*(y*2^72) ≤ (blend p q).b := by
  have hx := span (u := y*2^72) hp
  rw [mul_comm _ (x*2^72),mul_comm _ (p.a:ℝ),mul_comm _ (p.b:ℝ)] at hx
  have ha := span (u := (p.a:ℝ)) hq
  have hb := span (u := (p.b:ℝ)) hq
  simp only [blend,Int.cast_min,Int.cast_max,Int.cast_mul]
  exact ⟨(min_le_min ha.1 hb.1).trans hx.1,hx.2.trans (max_le_max ha.2 hb.2)⟩
theorem mul_ok (hp : p.ok x) (hq : q.ok y) : (mul p q).ok (x*y) := by
  have hh := blend_ok hp hq
  have h0 : (0:ℝ) < 2^72 := by positivity
  have h1 := (dp (a := (blend p q).a) qp).trans hh.1
  have h2 := hh.2.trans (upb (a := (blend p q).b) qp)
  rw [qeq] at h1 h2
  constructor
  · exact le_of_mul_le_mul_right (by convert h1 using 1; ring) h0
  · exact le_of_mul_le_mul_right (by convert h2 using 1; ring) h0

theorem pos (hp : p.ok x) (ha : 0 < p.a) : 0 < x := by
  have hx := hp.1
  have ha' : (0:ℝ) < p.a := by exact_mod_cast ha
  linarith only [ha',hx]
theorem inv_ok (hp : p.ok x) (ha : 0 < p.a) : (inv p).ok (x⁻¹) := by
  have hx := pos hp ha
  have hb : 0 < p.b := by
    have hb' : (0:ℝ) < p.b := (show (0:ℝ) < x*2^72 by positivity).trans_le hp.2
    exact_mod_cast hb'
  have h0 : (0:ℝ) < 2^72 := by positivity
  have h1 : (0:ℝ) ≤ down (Q*Q) p.b := by
    exact_mod_cast Int.ediv_nonneg (mul_self_nonneg Q) hb.le
  have h2 : (0:ℝ) ≤ up (Q*Q) p.a := by
    have h := upb (a:=Q*Q) ha
    rw [Int.cast_mul,qeq] at h
    exact nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ 2^72*2^72).trans h)
      (by exact_mod_cast ha)
  have h3 := (mul_le_mul_of_nonneg_left hp.2 h1).trans (dp hb)
  have h4 := (upb ha).trans (mul_le_mul_of_nonneg_left hp.1 h2)
  rw [Int.cast_mul,qeq] at h3 h4
  unfold I.ok Inside inv
  rw [inv_mul_eq_div]
  constructor
  · apply (le_div_iff₀ hx).mpr
    apply le_of_mul_le_mul_right _ h0
    rwa [mul_assoc]
  · apply (div_le_iff₀ hx).mpr
    apply le_of_mul_le_mul_right _ h0
    rwa [mul_assoc _ x]
theorem root_ok (hp : p.ok x) (ha : 0 < p.a) : (root p).ok (√x) := by
  have hx := pos hp ha
  have hn : 0 ≤ p.a*Q := mul_nonneg ha.le qp.le
  have h1 : ((Nat.sqrt (p.a*Q).toNat:ℝ))^2 ≤ (p.a:ℝ)*2^72 := by
    have m : ((Nat.sqrt (p.a*Q).toNat:ℤ))^2 ≤ p.a*Q := by
      convert (show ((Nat.sqrt (p.a*Q).toNat:ℤ))^2 ≤ ((p.a*Q).toNat:ℤ) from
        by exact_mod_cast Nat.sqrt_le' (p.a*Q).toNat) using 1
      rw [Int.toNat_of_nonneg hn]
    rw [←qeq]; exact_mod_cast m
  have h2 : (p.b:ℝ)*2^72 ≤ ((Nat.sqrt (p.b*Q).toNat:ℝ)+1)^2 := by
    have m : p.b*Q ≤ ((Nat.sqrt (p.b*Q).toNat:ℤ)+1)^2 := by
      refine (Int.self_le_toNat _).trans ?_
      rw [pow_two]
      exact_mod_cast (Nat.lt_succ_sqrt (p.b*Q).toNat).le
    rw [←qeq]; exact_mod_cast m
  have hl := h1.trans (mul_le_mul_of_nonneg_right hp.1 (by positivity))
  have hu := (mul_le_mul_of_nonneg_right hp.2 (by positivity : (0:ℝ) ≤ 2^72)).trans h2
  have eq : (√x*2^72)^2 = x*2^72*2^72 := by rw [mul_pow,sq_sqrt hx.le]; ring
  simp only [I.ok,Inside,root,Int.cast_natCast,Int.cast_add,Int.cast_one]
  rw [←eq] at hl hu
  exact ⟨le_of_sq_le_sq hl (by positivity),le_of_sq_le_sq hu (by positivity)⟩

end Thomson.Graph18.Fixed
