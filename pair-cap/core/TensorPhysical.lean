import TensorCoin
import BatchPairBridge
import BankMap
namespace Thomson.FixedRows.B6.Coin
open Radix Radix.Collection GridPoly PairModel PairModel.Layout PairEdge Sem Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def slot (p : Config) (n : ℕ) :=
  orbit (Mix.tripleTerm p (n/1024) ((n/32)%32) (n%32))

theorem at_pack (p : Config) {a b c : ℕ} (hb : b < 32) (hc : c < 32) :
    slot p (pack a b c) = orbit (Mix.tripleTerm p a b c) := by
  unfold slot pack
  rw [show (1024*a+32*b+c)/1024=a by omega,
    show ((1024*a+32*b+c)/32)%32=b by omega,
    show (1024*a+32*b+c)%32=c by omega]

theorem at_end (p : Config) {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    slot p (finalStep a b c) = orbit (Mix.tripleTerm p a b c) := by
  unfold finalStep
  split
  · exact at_pack p hb hc
  · rw [at_pack p ha hc, Mix.swap12]

theorem at_next (p : Config) {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    slot p (nextStep a b c) = orbit (Mix.tripleTerm p a b c) := by
  unfold nextStep
  split
  · exact at_end p ha hb hc
  · rw [at_end p ha hc hb, Mix.swap23]

theorem at_key (p : Config) {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    slot p (key a b c) = orbit (Mix.tripleTerm p a b c) := by
  unfold key
  split
  · exact at_next p ha hb hc
  · rw [at_next p hb ha hc,Mix.swap12]

theorem at_T (p : Config) (e : Edge) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 550) :
    slot p (fromT k) = withOne (Tval p e) k := by
  have sm (j : ℕ) : atSlot triple24 (k-1) j < 32 := Nat.mod_lt _ (by decide)
  rw [fromT,at_key p (sm 0) (sm 1) (sm 2),withOne,if_neg (by omega),
    T_agrees _ _ _ (by omega),← show 1 + (k-1) = k by omega, triple_id p e (k-1) (by omega)]
  simp only [show 1+(k-1) = k by omega,Mix.rawT]

theorem T_value (p : Config) (e : Edge) {v : Radix.Vec} (h : inside v = true) :
    value (slot p) (tripleRows v) = value (withOne (Tval p e)) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [inside,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show tripleRows ((i,c)::v) = (fromT i,c)::tripleRows v from rfl,
      value,value,at_T p e h.1, ih h.2]

theorem stable (x : ℕ → ℝ) (v : Radix.Vec) : value x (sorted v) = value x v := by
  suffices hs : ∀ {u w : Radix.Vec}, u.Perm w → value x u = value x w from
    hs (List.mergeSort_perm ..)
  intro u w h
  induction h with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨k,t⟩ := a
    rw [value,value,ih]
  | swap a b l =>
    obtain ⟨i,t⟩ := a
    obtain ⟨j,u⟩ := b
    simp only [value]
    ring
  | trans _ _ a b => exact a.trans b

def X0 (p : Config) (u : Inj 3) := Mix.factorT p u 0 1
def Y0 (p : Config) (u : Inj 3) := Mix.factorT p u 0 2
def Z0 (p : Config) (u : Inj 3) := Mix.factorT p u 1 2

theorem row_value (p : Config) {a k : ℕ} (ha : a < 32) (hk : k < 32)
    (j : ℕ) (ys : Poly) (hj : j + ys.length ≤ 32) :
    value (slot p) (line a k j ys) =
      orbit (fun u => X0 p u a * evalChunk (Y0 p u) j ys * Z0 p u k) := by
  induction ys generalizing j with
  | nil => simp [line,value,evalChunk,orbit]
  | cons c cs ih =>
    rw [List.length_cons] at hj
    rw [line,value,at_key p ha (by omega) hk,ih (j+1) (by omega)]
    have t (u : Inj 3) : X0 p u a * evalChunk (Y0 p u) j (c::cs) * Z0 p u k =
        (c:ℝ) * Mix.tripleTerm p a j k u + X0 p u a * evalChunk (Y0 p u) (j+1) cs * Z0 p u k := by
      rw [evalChunk]
      unfold Mix.tripleTerm X0 Y0 Z0
      ring
    simp only [t,orbit,sum_add_distrib,←mul_sum,add_div,mul_div_assoc]

theorem block_value (p : Config) {k : ℕ} (hk : k < 32) (ys : Poly) (hy : ys.length ≤ 32)
    (i : ℕ) (xs : Poly) (hx : i + xs.length ≤ 32) :
    value (slot p) (block k ys i xs) =
      orbit (fun u => evalChunk (X0 p u) i xs * evalChunk (Y0 p u) 0 ys * Z0 p u k) := by
  induction xs generalizing i with
  | nil => simp [block,value,evalChunk,orbit]
  | cons c cs ih =>
    rw [List.length_cons] at hx
    rw [block,join_eval,value_scale,row_value p (by omega) hk _ _ (by omega),ih (i+1) (by omega)]
    simp only [orbit,evalChunk,add_mul,mul_assoc,sum_add_distrib,←mul_sum,add_div,mul_div_assoc]

def charge (p : Config) (r : Part) := (r.w:ℝ) *
  orbit (fun u => evalChunk (X0 p u) 0 r.a * evalChunk (Y0 p u) 0 r.b * Z0 p u r.k) / r.d

theorem coin_price (p : Config) {r : Part} (h : fits r = true) :
    price (slot p) (coin r) = charge p r := by
  simp only [fits,decide_eq_true_eq] at h
  simp only [coin,price,value_scale,block_value p h.2.2 _ h.2.1 0 r.a (by simpa using h.1),charge]

end
end Thomson.FixedRows.B6.Coin
#print axioms Thomson.FixedRows.B6.Coin.coin_price
#print axioms Thomson.FixedRows.B6.Coin.T_value
