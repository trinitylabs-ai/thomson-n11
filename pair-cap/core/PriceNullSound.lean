import PriceNull
import BatchPairMixed
import BatchPairIdealDone

namespace Thomson.Radix.Free
open Collection Collection.B6 Mixed Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def t (w : Window) (p : Config) (e : Edge) (i : ℕ) := Mode.eval w p e (t24Mode e i)
def y (w : Window) (p : Config) (e : Edge) := withOne (t w p e)

theorem dx_window (w : Window) (p : Config) (e : Edge) :
    (fun i => Mode.eval w p e (d16Mode e i)) = Dval p e := by
  funext i
  unfold Dval d16Mode
  split_ifs <;> rfl

theorem ty (w : Window) (p : Config) (e : Edge) {i : ℕ} (h : i < 600 ∨ 649 ≤ i) :
    y w p e i = TX p e i := by
  unfold y TX withOne t Tval
  by_cases h0 : i = 0
  · simp only [h0,if_pos]
  rw [if_neg h0]
  rcases h with h|h
  · rw [t24Mode,if_pos (by omega),t24Global]
    split_ifs <;> rfl
  · rw [t24Mode,if_neg (by omega),if_neg (by omega)]
    split <;> rfl

theorem value_eq {v : Vec} {x z : ℕ → ℝ} {f : ℕ → Bool} (hv : v.all (fun t => f t.1) = true)
    (h : ∀ i, f i = true → x i = z i) : value x v = value z v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hv
    rw [value,value,h _ hv.1,ih hv.2]

theorem zeroMass.eq {a : Arm} (ha : zeroMass a) (p : Config) (e : Edge) :
    price (DX p e) a = 0 := by
  rw [price,mass_eq p e _ ha.1,sound ha.2,value,zero_div]

theorem zeroChord.eq {a : Arm} (ha : zeroChord a) {p : Config} (s : OnUnitSphere p)
    (hc : NoCollisions p) (e : Edge) : price (DX p e) a = 0 := by
  have h := sound ha.2 (nu p)
  rw [chord_eq s hc e _ ha.1,value] at h
  rw [price,(mul_eq_zero.mp h).resolve_left (by norm_num),zero_div]

theorem zeroCross.eq {a b : Arm} {j : Vec} (h : zeroCross a b j)
    (w : Window) {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p) (e : Edge) :
    price (DX p e) a + price (y w p e) b = 0 := by
  obtain ⟨apos,bpos,ad,bt,hj,done,h0⟩ := h
  have hv : value (arg p) j = 0 := by
    have hz := sound h0 (nu p)
    rw [send_eval (f:=fun i => decide (i ≤ 50)) hj
        (fun i h => toNu_eval hs hc i (of_decide_eq_true h)),value] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hc' := sound done (arg p)
  rw [common,value_append,value_scale,value_scale,
    send_eval (f:=canD) ad (sendD_eval p e),right_eq p e _ bt,hv] at hc'
  have htb : value (y w p e) b.2 = value (TX p e) b.2 := by
    apply value_eq (f:=canT) bt
    intro i hi
    apply ty
    by_cases hh : 550 < i
    · rw [canT,if_pos hh,decide_eq_true_eq] at hi
      exact Or.inl (by omega)
    exact Or.inl (by omega)
  rw [price,price,htb]
  push_cast at hc'
  rw [show (2:ℝ)^16 = 65536 by norm_num] at hc'
  exact clear_den (Nat.cast_pos.mpr apos) (Nat.cast_pos.mpr bpos) (show (0:ℝ)<65536 by norm_num) hc'

end
end Thomson.Radix.Free
#print axioms Thomson.Radix.Free.zeroCross.eq
