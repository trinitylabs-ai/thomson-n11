import EarlyJetBin
import EarlyJetEncode
import EarlyJetSeries
namespace Thomson.EarlyJet.Kro
open Finset Packed
set_option maxHeartbeats 900000
noncomputable section

structure Point where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Slot n encodes the three exponents of b,c,d. At total degree m,
the remaining power of a can be recovered without an additional axis. -/
def deg (n : ℕ) := n%9 + (n/9)%9 + n/81
def val (y : Point) (m n : ℕ) :=
  y.a^(m-deg n) * y.b^(n%9) * y.c^((n/9)%9) * y.d^(n/81)

theorem mono_law (y : Point) {m d n k : ℕ} (hn : deg n ≤ m) (hk : deg k ≤ d)
    (h : m+d ≤ 8) :
    deg (n+k) ≤ m+d ∧ val y (m+d) (n+k) = val y m n * val y d k := by
  have dm (i j : ℕ) (p : i%9+j%9 < 9) :
      (i+j)%9=i%9+j%9 ∧ (i+j)/9=i/9+j/9 :=
    ⟨by rw [Nat.add_mod,Nat.mod_eq_of_lt p],
     by rw [Nat.add_div (by decide : 0 < 9),if_neg (not_le.mpr p),add_zero]⟩
  have sm (i) : i%9 ≤ deg i := (Nat.le_add_right _ (i/9%9)).trans (Nat.le_add_right _ _)
  have md (i) : i/9%9 ≤ deg i := (Nat.le_add_left _ (i%9)).trans (Nat.le_add_right _ _)
  have he := Nat.lt_succ_of_le ((Nat.add_le_add hn hk).trans h)
  have lo := Nat.lt_of_le_of_lt (Nat.add_le_add (sm n) (sm k)) he
  have hi := Nat.lt_of_le_of_lt (Nat.add_le_add (md n) (md k)) he
  obtain ⟨hb,hb'⟩ := dm _ _ lo
  obtain ⟨hc,hd⟩ := dm _ _ hi
  have dv (a : ℕ) : a/81=a/9/9 := (Nat.div_div_eq_div_mul a 9 9).symm
  have he : deg (n+k) = deg n + deg k := by
    unfold deg
    rw [dv (n+k),dv n,dv k,hb,hb',hc,hd]
    ac_rfl
  have ha : m+d-deg (n+k) = m-deg n + (d-deg k) := by rw [he]; exact (show ∀ a b, a ≤ m → b ≤ d → m+d-(a+b)=m-a+(d-b) by intros; omega) _ _ hn hk
  refine ⟨he.trans_le (Nat.add_le_add hn hk),?_⟩
  unfold val
  rw [ha,dv (n+k),dv n,dv k,hb,hb',hc,hd,pow_add,pow_add,pow_add,pow_add]
  ac_rfl

end
end Thomson.EarlyJet.Kro
