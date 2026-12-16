import PriceAt
import PriceNullSound
namespace Thomson.Radix.Free
open Collection Collection.B6 Mixed Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem wideCross.eq {k : Nat} {a b : Arm} {j : Vec} (h : wideCross k a b j)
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
#print axioms Thomson.Radix.Free.wideCross.eq
