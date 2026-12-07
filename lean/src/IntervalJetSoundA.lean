import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import IntervalJetCore

/-!
# Interval jets, soundness part A: interval arithmetic

`mem x a` says that the real number `x` lies in the fixed-point interval `a`
(an integer `m` stands for `m / 2^96`).  Every interval operation of
`IntervalJetCore` is shown to respect `mem`.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

theorem S_pos : (0 : ℤ) < S := by decide

theorem S_real_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos

/-- The real number `x` lies in the interval `a`. -/
def mem (x : ℝ) (a : I) : Prop :=
  (a.lo : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (a.hi : ℝ)

theorem mem_zero : mem 0 I.zero := by
  simp [mem, I.zero]

theorem mem_one : mem 1 I.one := by
  simp [mem, I.one]

theorem mem_pt (n : ℤ) : mem ((n : ℝ) / (S : ℝ)) (I.pt n) := by
  have h := S_real_pos
  simp only [mem, I.pt]
  rw [div_mul_cancel₀ _ h.ne']
  exact ⟨le_rfl, le_rfl⟩

theorem mem_half : mem (1 / 2) I.half := by
  simp only [mem, I.half, S]
  norm_num

theorem mem_quarter : mem (1 / 4) I.quarter := by
  simp only [mem, I.quarter, S]
  norm_num

theorem mem_two : mem 2 I.two := by
  simp only [mem, I.two]
  push_cast
  exact ⟨le_rfl, le_rfl⟩

theorem mem_six : mem 6 I.six := by
  simp only [mem, I.six]
  push_cast
  exact ⟨le_rfl, le_rfl⟩

theorem mem_c38 : mem (3 / 8) I.c38 := by
  simp only [mem, I.c38, S]
  norm_num

theorem mem_add {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) :
    mem (x + y) (a.add b) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  simp only [mem, I.add]
  push_cast
  rw [add_mul]
  constructor <;> linarith

theorem mem_sub {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) :
    mem (x - y) (a.sub b) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  simp only [mem, I.sub]
  push_cast
  rw [sub_mul]
  constructor <;> linarith

theorem mem_neg {x : ℝ} {a : I} (hx : mem x a) : mem (-x) a.neg := by
  obtain ⟨h1, h2⟩ := hx
  simp only [mem, I.neg]
  push_cast
  rw [neg_mul]
  constructor <;> linarith

theorem fdown_le (n : ℤ) : ((I.fdown n : ℤ) : ℝ) * (S : ℝ) ≤ (n : ℝ) := by
  have h : n / S * S ≤ n := Int.ediv_mul_le n S_pos.ne'
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  exact h'

theorem le_fup (n : ℤ) : (n : ℝ) ≤ ((I.fup n : ℤ) : ℝ) * (S : ℝ) := by
  have h : (-n) / S * S ≤ -n := Int.ediv_mul_le (-n) S_pos.ne'
  have h' := (Int.cast_le (R := ℝ)).mpr h
  simp only [I.fup]
  push_cast at h' ⊢
  linarith

theorem corner_lower {a1 a2 b1 b2 X Y : ℝ} (h1 : a1 ≤ X) (h2 : X ≤ a2)
    (h3 : b1 ≤ Y) (h4 : Y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ X * Y := by
  simp only [min_le_iff]
  rcases le_total 0 Y with hY | hY
  · rcases le_total 0 a1 with ha | ha
    · left; left
      nlinarith [mul_le_mul_of_nonneg_right h1 hY, mul_le_mul_of_nonneg_left h3 ha]
    · left; right
      nlinarith [mul_le_mul_of_nonneg_right h1 hY, mul_le_mul_of_nonpos_left h4 ha]
  · rcases le_total 0 a2 with ha | ha
    · right; left
      nlinarith [mul_le_mul_of_nonpos_right h2 hY, mul_le_mul_of_nonneg_left h3 ha]
    · right; right
      nlinarith [mul_le_mul_of_nonpos_right h2 hY, mul_le_mul_of_nonpos_left h4 ha]

theorem corner_upper {a1 a2 b1 b2 X Y : ℝ} (h1 : a1 ≤ X) (h2 : X ≤ a2)
    (h3 : b1 ≤ Y) (h4 : Y ≤ b2) :
    X * Y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  simp only [le_max_iff]
  rcases le_total 0 Y with hY | hY
  · rcases le_total 0 a2 with ha | ha
    · right; right
      nlinarith [mul_le_mul_of_nonneg_right h2 hY, mul_le_mul_of_nonneg_left h4 ha]
    · right; left
      nlinarith [mul_le_mul_of_nonneg_right h2 hY, mul_le_mul_of_nonpos_left h3 ha]
  · rcases le_total 0 a1 with ha | ha
    · left; right
      nlinarith [mul_le_mul_of_nonpos_right h1 hY, mul_le_mul_of_nonneg_left h4 ha]
    · left; left
      nlinarith [mul_le_mul_of_nonpos_right h1 hY, mul_le_mul_of_nonpos_left h3 ha]

theorem eq_zero_of_mem_isZero {x : ℝ} {a : I} (hx : mem x a) (h : a.isZero = true) :
    x = 0 := by
  have hS := S_real_pos
  have h' : a.lo = 0 ∧ a.hi = 0 := by simpa [I.isZero] using h
  obtain ⟨h1, h2⟩ := hx
  rw [h'.1] at h1
  rw [h'.2] at h2
  have h0 : x * (S : ℝ) = 0 := le_antisymm (by simpa using h2) (by simpa using h1)
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd h hS.ne'

theorem mem_mul {x y : ℝ} {a b : I} (hx : mem x a) (hy : mem y b) :
    mem (x * y) (a.mul b) := by
  have hS := S_real_pos
  by_cases hz : (a.isZero || b.isZero) = true
  · have h0 : x * y = 0 := by
      rcases (Bool.or_eq_true _ _).mp hz with h | h
      · rw [eq_zero_of_mem_isZero hx h, zero_mul]
      · rw [eq_zero_of_mem_isZero hy h, mul_zero]
    simp only [I.mul, hz, cond_true]
    rw [h0]
    exact mem_zero
  · have hz' : (a.isZero || b.isZero) = false := by simpa using hz
    simp only [I.mul, hz', cond_false]
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hy
    have hl := corner_lower h1 h2 h3 h4
    have hu := corner_upper h1 h2 h3 h4
    constructor
    · have h5 := fdown_le (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))
      push_cast at h5
      have h6 : ((I.fdown (min (min (a.lo * b.lo) (a.lo * b.hi))
          (min (a.hi * b.lo) (a.hi * b.hi))) : ℤ) : ℝ) * (S : ℝ) ≤ (x * y * (S : ℝ)) * (S : ℝ) := by
        calc _ ≤ _ := h5
          _ ≤ x * (S : ℝ) * (y * (S : ℝ)) := hl
          _ = _ := by ring
      exact le_of_mul_le_mul_right h6 hS
    · have h5 := le_fup (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
      push_cast at h5
      have h6 : (x * y * (S : ℝ)) * (S : ℝ) ≤ ((I.fup (max (max (a.lo * b.lo) (a.lo * b.hi))
          (max (a.hi * b.lo) (a.hi * b.hi))) : ℤ) : ℝ) * (S : ℝ) := by
        calc (x * y * (S : ℝ)) * (S : ℝ) = x * (S : ℝ) * (y * (S : ℝ)) := by ring
          _ ≤ _ := hu
          _ ≤ _ := h5
      exact le_of_mul_le_mul_right h6 hS

theorem mem_scale {y : ℝ} {b : I} (c : ℤ) (hy : mem y b) :
    mem ((c : ℝ) / (S : ℝ) * y) (I.scale c b) := by
  have hS := S_real_pos
  by_cases hz : b.isZero = true
  · rw [eq_zero_of_mem_isZero hy hz, mul_zero]
    simp only [I.scale, hz, cond_true]
    exact mem_zero
  have hz' : b.isZero = false := by simpa using hz
  obtain ⟨h3, h4⟩ := hy
  have key : (c : ℝ) / (S : ℝ) * y * (S : ℝ) * (S : ℝ) = (c : ℝ) * (y * (S : ℝ)) := by
    field_simp
  by_cases hc : 0 ≤ c
  · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [I.scale, hz', cond_false, decide_eq_true hc, cond_true]
    constructor
    · have h5 := fdown_le (c * b.lo)
      push_cast at h5
      have h6 : ((I.fdown (c * b.lo) : ℤ) : ℝ) * (S : ℝ)
          ≤ ((c : ℝ) / (S : ℝ) * y * (S : ℝ)) * (S : ℝ) := by
        rw [key]
        exact le_trans h5 (mul_le_mul_of_nonneg_left h3 hc')
      exact le_of_mul_le_mul_right h6 hS
    · have h5 := le_fup (c * b.hi)
      push_cast at h5
      have h6 : ((c : ℝ) / (S : ℝ) * y * (S : ℝ)) * (S : ℝ)
          ≤ ((I.fup (c * b.hi) : ℤ) : ℝ) * (S : ℝ) := by
        rw [key]
        exact le_trans (mul_le_mul_of_nonneg_left h4 hc') h5
      exact le_of_mul_le_mul_right h6 hS
  · have hc' : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := le_of_lt (not_le.mp hc)
      exact_mod_cast this
    simp only [I.scale, hz', cond_false, decide_eq_false hc]
    constructor
    · have h5 := fdown_le (c * b.hi)
      push_cast at h5
      have h6 : ((I.fdown (c * b.hi) : ℤ) : ℝ) * (S : ℝ)
          ≤ ((c : ℝ) / (S : ℝ) * y * (S : ℝ)) * (S : ℝ) := by
        rw [key]
        exact le_trans h5 (mul_le_mul_of_nonpos_left h4 hc')
      exact le_of_mul_le_mul_right h6 hS
    · have h5 := le_fup (c * b.lo)
      push_cast at h5
      have h6 : ((c : ℝ) / (S : ℝ) * y * (S : ℝ)) * (S : ℝ)
          ≤ ((I.fup (c * b.lo) : ℤ) : ℝ) * (S : ℝ) := by
        rw [key]
        exact le_trans (mul_le_mul_of_nonpos_left h3 hc') h5
      exact le_of_mul_le_mul_right h6 hS

theorem pos_of_mem {x : ℝ} {a : I} (hx : mem x a) (hpos : 0 < a.lo) : 0 < x := by
  have hS := S_real_pos
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hxS : 0 < x * (S : ℝ) := lt_of_lt_of_le hlo hx.1
  exact (mul_pos_iff_of_pos_right hS).mp hxS

theorem mem_inv {x : ℝ} {a : I} (hx : mem x a) (hpos : 0 < a.lo) : mem x⁻¹ a.inv := by
  have hS := S_real_pos
  have hx0 := pos_of_mem hx hpos
  obtain ⟨h1, h2⟩ := hx
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hxS : 0 < x * (S : ℝ) := mul_pos hx0 hS
  have hhi : (0 : ℝ) < (a.hi : ℝ) := lt_of_lt_of_le hxS h2
  have hhiZ : (0 : ℤ) < a.hi := by exact_mod_cast hhi
  have hS2 : ((S2 : ℤ) : ℝ) = (S : ℝ) * (S : ℝ) := by simp [S2]
  have hrew : x⁻¹ * (S : ℝ) = (S : ℝ) * (S : ℝ) / (x * (S : ℝ)) := by
    field_simp
  simp only [mem, I.inv]
  rw [hrew]
  constructor
  · have h5 : S2 / a.hi * a.hi ≤ S2 := Int.ediv_mul_le S2 hhiZ.ne'
    have h5' := (Int.cast_le (R := ℝ)).mpr h5
    push_cast at h5'
    rw [hS2] at h5'
    have hq : (0 : ℝ) ≤ ((S2 / a.hi : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ S2 / a.hi := Int.ediv_nonneg (by decide) hhiZ.le
      exact_mod_cast this
    rw [le_div_iff₀ hxS]
    exact le_trans (mul_le_mul_of_nonneg_left h2 hq) h5'
  · have h5 : (-S2) / a.lo * a.lo ≤ -S2 := Int.ediv_mul_le (-S2) hpos.ne'
    have h5' := (Int.cast_le (R := ℝ)).mpr h5
    push_cast at h5' ⊢
    rw [hS2] at h5'
    have h6 : (S : ℝ) * (S : ℝ) ≤ -((-S2 / a.lo : ℤ) : ℝ) * (a.lo : ℝ) := by linarith
    have hq : (0 : ℝ) ≤ -((-S2 / a.lo : ℤ) : ℝ) := by
      have hp : (0 : ℝ) ≤ -((-S2 / a.lo : ℤ) : ℝ) * (a.lo : ℝ) :=
        le_trans (mul_pos hS hS).le h6
      exact nonneg_of_mul_nonneg_left hp hlo
    rw [div_le_iff₀ hxS]
    exact le_trans h6 (mul_le_mul_of_nonneg_left h1 hq)

theorem sqrt_bounds {x : ℝ} {lo hi l h : ℤ} (h1 : (lo : ℝ) ≤ x * (S : ℝ))
    (h2 : x * (S : ℝ) ≤ (hi : ℝ)) (hl : l * l ≤ lo * S) (hh : hi * S ≤ h * h)
    (hl0 : 0 < l) (hh0 : 0 ≤ h) (hlo : 0 < lo) :
    (l : ℝ) ≤ Real.sqrt x * (S : ℝ) ∧ Real.sqrt x * (S : ℝ) ≤ (h : ℝ) := by
  have hS := S_real_pos
  have hl' : (l : ℝ) * (l : ℝ) ≤ (lo : ℝ) * (S : ℝ) := by exact_mod_cast hl
  have hh' : (hi : ℝ) * (S : ℝ) ≤ (h : ℝ) * (h : ℝ) := by exact_mod_cast hh
  have hl0' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl0
  have hh0' : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh0
  have hrew : Real.sqrt x * (S : ℝ) = Real.sqrt (x * (S : ℝ) ^ 2) := by
    rw [Real.sqrt_mul' x (sq_nonneg _), Real.sqrt_sq hS.le]
  rw [hrew]
  constructor
  · have hle : (l : ℝ) ^ 2 ≤ x * (S : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hS.le
      nlinarith
    calc (l : ℝ) = Real.sqrt ((l : ℝ) ^ 2) := (Real.sqrt_sq hl0'.le).symm
      _ ≤ Real.sqrt (x * (S : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
  · have hle : x * (S : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 hS.le
      nlinarith
    calc Real.sqrt (x * (S : ℝ) ^ 2) ≤ Real.sqrt ((h : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = (h : ℝ) := Real.sqrt_sq hh0'

theorem mem_sqrt {x : ℝ} {a : I} (hx : mem x a) (hok : (sqrtI a).1 = true) :
    mem (Real.sqrt x) (sqrtI a).2 ∧ 0 < x ∧ 0 < (sqrtI a).2.lo := by
  obtain ⟨h1, h2⟩ := hx
  simp only [sqrtI, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hpos, hl⟩, hh⟩, hl0⟩ := hok
  refine ⟨?_, pos_of_mem ⟨h1, h2⟩ hpos, hl0⟩
  exact sqrt_bounds h1 h2 hl hh hl0
    (Int.add_nonneg (Int.natCast_nonneg _) (by decide)) hpos

/-! ### Lists and jets -/

theorem nth_tab {α : Type} (d : α) :
    ∀ (m : ℕ) (f : ℕ → α) (a : ℕ), a < m → nth d (tab m f) a = f a
  | 0, _, a, h => absurd h (Nat.not_lt_zero a)
  | _ + 1, _, 0, _ => rfl
  | m + 1, f, a + 1, h => by
      show nth d (tab m (fun a => f (a + 1))) a = f (a + 1)
      exact nth_tab d m (fun a => f (a + 1)) a (Nat.lt_of_succ_lt_succ h)

theorem gAt_mk' {m : ℕ} {d3 ok : Bool} {v : I} {G : ℕ → I} {H : ℕ → ℕ → I}
    {T3 : ℕ → ℕ → ℕ → I} {a : ℕ} (h : a < m) :
    (Jet.mk' m d3 ok v G H T3).gAt a = G a :=
  nth_tab _ _ _ _ h

theorem hAt_mk' {m : ℕ} {d3 ok : Bool} {v : I} {G : ℕ → I} {H : ℕ → ℕ → I}
    {T3 : ℕ → ℕ → ℕ → I} {a b : ℕ} (ha : a < m) (hb : b < m) :
    (Jet.mk' m d3 ok v G H T3).hAt a b = H a b := by
  simp only [Jet.hAt, Jet.mk']
  rw [nth_tab _ _ _ _ ha, nth_tab _ _ _ _ hb]

theorem tAt_mk' {m : ℕ} {ok : Bool} {v : I} {G : ℕ → I} {H : ℕ → ℕ → I}
    {T3 : ℕ → ℕ → ℕ → I} {a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    (Jet.mk' m true ok v G H T3).tAt a b c = T3 a b c := by
  simp only [Jet.tAt, Jet.mk', cond_true]
  rw [nth_tab _ _ _ _ ha, nth_tab _ _ _ _ hb, nth_tab _ _ _ _ hc]

theorem ok_mk' {m : ℕ} {d3 ok : Bool} {v : I} {G : ℕ → I} {H : ℕ → ℕ → I}
    {T3 : ℕ → ℕ → ℕ → I} : (Jet.mk' m d3 ok v G H T3).ok = ok := rfl

theorem v_mk' {m : ℕ} {d3 ok : Bool} {v : I} {G : ℕ → I} {H : ℕ → ℕ → I}
    {T3 : ℕ → ℕ → ℕ → I} : (Jet.mk' m d3 ok v G H T3).v = v := rfl

theorem settle_eq {J : Jet} (h : J.settle.ok = true) : J.settle = J := by
  by_cases hc : (J.ok && J.v.wf && allWf J.g && allWf2 J.h && allWf3 J.t) = true
  · simp only [Jet.settle, hc, cond_true]
  · have hc' : (J.ok && J.v.wf && allWf J.g && allWf2 J.h && allWf3 J.t) = false := by
      simpa using hc
    simp only [Jet.settle, hc', cond_false, Jet.bad] at h
    exact absurd h (by decide)

theorem settle_ok {J : Jet} (h : J.settle.ok = true) : J.ok = true := by
  rw [settle_eq h] at h
  exact h

end IJet

#print axioms IJet.mem_mul
#print axioms IJet.mem_scale
#print axioms IJet.mem_inv
#print axioms IJet.mem_sqrt
#print axioms IJet.settle_eq
