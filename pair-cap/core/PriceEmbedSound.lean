import PriceEmbed
import PriceNullSound
namespace Thomson.Radix.Free
open Collection Thomson.PairModel Thomson.PairEdge Thomson.FixedRows
  Thomson.FixedRows.Unconditional Thomson.FixedRows.B6
open Collection.B6 (DX)
noncomputable section
set_option maxHeartbeats 1600000

theorem embed_value (x : ℕ → ℝ) (g : ℕ → ℕ) (v : Vec) :
    value (x : ℕ → ℝ) (embed (g : ℕ → ℕ) v) = value (x ∘ g) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,z⟩ := a
    rw [embed,List.map_cons,value,value]
    exact congrArg (_ + ·) ih

def x14 (w : Window) (p : Config) (e : Edge) (i : ℕ) := Mode.eval w p e (d14Mode e i)
theorem balance (w : Window) (p : Config) (e : Edge) (i : ℕ) :
    Dval p e (lift14 i) = x14 w p e i := by
  unfold Dval x14 lift14
  split_ifs with h k l r
  · rw [d16Mode,d14Mode]
    by_cases h0 : i = 0
    · rw [if_pos h0,if_pos h0];rfl
    rw [if_neg h0,if_neg h0,if_pos h,if_pos (show i ≤ 17 by omega)]
    rfl
  · rw [d16Mode,if_neg (by omega),if_neg (by omega),if_pos (by omega),
        d14Mode,if_neg (by omega),if_neg h,if_pos k,show i+2-18 = i-16 by omega]
    rfl
  · rw [d16Mode,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        d14Mode,if_neg (by omega),if_neg h,if_neg k,if_pos l,show i+59-222 = i-163 by omega]
    rfl
  · rw [d16Mode,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        d14Mode,if_neg (by omega),if_neg h,if_neg k,if_neg l,if_pos r,show 3934-(i+1757) = 2177-i by omega]
    rfl
  · rw [d14Mode,if_neg (by omega),if_neg h,if_neg k,if_neg l,if_neg r]
    rfl

theorem lifted (w : Window) (p : Config) (e : Edge) (r : Row) :
    price (DX p e) (r.den,embed lift14 (dense r)) = r.value (x14 w p e) := by
  rw [price,embed_value]
  apply dense_eval _ _ _ rfl
  intro i hi
  rw [Function.comp_apply,DX,withOne,if_neg (show lift14 i ≠ 0 by unfold lift14; split_ifs <;> omega)]
  exact balance w p e i

theorem neg_price (x : ℕ → ℝ) (h : ∀ k, |x k| ≤ 1) (v : Vec) :
    -value x v ≤ (mass v:ℝ) := by
  induction v with
  | nil => simp [value,mass]
  | cons a v ih =>
    obtain ⟨k,z⟩ := a
    have h₁ : -((z:ℝ) * x k) ≤ |(z:ℝ)| := (neg_le_abs ((z:ℝ) * x k)).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (h k))
    rw [value,neg_add,mass,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    exact add_le_add h₁ ih

theorem pays.bound {d : Arm} {a : Invoice} (ha : pays d a)
    (x : ℕ → ℝ) (h : ∀ k, |x k| ≤ 1) :
    -price x d ≤ (a.debitNum:ℝ)/a.debitDen := by
  have he : ((mass d.2:ℕ):ℝ) * a.debitDen ≤ (a.debitNum:ℝ) * d.1 := by exact_mod_cast ha.2.2
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr ha.1
  have hh := Nat.cast_pos (α:=ℝ) |>.mpr ha.2.1
  rw [price,← neg_div]
  exact (div_le_div_of_nonneg_right (neg_price x h d.2) hd.le).trans
    ((div_le_div_iff₀ hd hh).mpr he)

theorem y_abs {w : Window} {p : Config} {e : Edge} {m : ℝ}
    (h : Support w p m e) (k : ℕ) : |y w p e k| ≤ 1 := by
  rw [y,withOne]
  split
  · simp
  exact mode_abs h _
end
end Thomson.Radix.Free
#print axioms Thomson.Radix.Free.lifted
#print axioms Thomson.Radix.Free.pays.bound
