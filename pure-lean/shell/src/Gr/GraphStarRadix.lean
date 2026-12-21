import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Signed integer packing for linear certificates. No modular tests, no
   hashing assumption. Each slot has absolute weight strictly below B. -/
namespace Thomson.G725.Digits
noncomputable section
set_option maxHeartbeats 4500000
set_option Elab.async false
structure Sum where
  z : ℤ
  w : ℕ
def none : Sum := ⟨0,0⟩
def digit (b i : ℕ) : Sum := ⟨(b^i:ℕ),1⟩
def add (p q : Sum) := Sum.mk (p.z+q.z) (p.w+q.w)
def prod (k : ℤ) (p : Sum) := Sum.mk (k*p.z) (k.natAbs*p.w)

inductive Enc (x : ℕ → ℝ) (b n : ℕ) : Sum → ℝ → Prop
 | empty (w : ℕ) : Enc x b n ⟨0,w⟩ 0
 | atom (i : ℕ) (hi : i < n) : Enc x b n (digit b i) (x i)
 | plus {p q : Sum} {r s : ℝ} (h : Enc x b n p r) (g : Enc x b n q s) :
     Enc x b n (add p q) (r+s)
 | times {p : Sum} {r : ℝ} (k : ℤ) (h : Enc x b n p r) : Enc x b n (prod k p) ((k:ℝ)*r)
variable {b n : ℕ} {x : ℕ → ℝ} {p q : Sum} {r s : ℝ}

theorem bottom (h : Enc x b 0 p r) : r = 0 := by
  induction h with
  | empty => rfl
  | atom i hi => omega
  | plus _ _ a c => rw [a,c,add_zero]
  | times _ _ a => rw [a,mul_zero]

theorem peel (h : Enc x b (n+1) p r) :
    ∃ (v a : ℤ) (t : ℝ), v.natAbs ≤ p.w ∧ p.z = v + b*a ∧ r = v*x 0 + t ∧
      Enc (fun i => x (i+1)) b n ⟨a,p.w⟩ t := by
  induction h with
  | empty w =>
    refine ⟨0,0,0,by simp,by simp,by simp,.empty w⟩
  | atom i hi =>
    cases i with
    | zero => exact ⟨1,0,0,by simp [digit],by simp [digit],by simp,.empty 1⟩
    | succ i =>
      refine ⟨0,(b^i:ℕ),x (i+1),by simp [digit],by simp [digit,pow_succ',Nat.cast_mul],
        by simp,Enc.atom (x:=fun i => x (i+1)) (b:=b) (n:=n) i (by omega)⟩
  | @plus p q r s _ _ a c =>
    obtain ⟨v,j,t,hv,hj,ht,e⟩ := a
    obtain ⟨w,k,u,hw,hk,hu,f⟩ := c
    refine ⟨v+w,j+k,t+u,le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hv hw),?_,?_,e.plus f⟩
    · simp only [add,hj,hk]; ring
    · rw [ht,hu,Int.cast_add]; ring
  | @times p r k _ a =>
    obtain ⟨v,j,t,hv,hj,ht,e⟩ := a
    refine ⟨k*v,k*j,k*t,?_,?_,?_,e.times k⟩
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hv
    · simp only [prod,hj]; ring
    · rw [ht,Int.cast_mul]; ring

theorem zero (h : Enc x b n p r) (hm : p.w < b) (he : p.z = 0) : r = 0 := by
  induction n generalizing x p r with
  | zero => exact bottom h
  | succ n ih =>
    obtain ⟨v,a,t,hv,ha,ht,hh⟩ := peel h
    have z : a = 0 := by
      by_contra nh
      have z' : v = -((b:ℤ)*a) := by omega
      have hw : b ≤ v.natAbs := by
        rw [z',Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr nh)
      omega
    subst a
    have g : v = 0 := by simpa [he] using ha.symm
    rw [ht,g,ih hh hm rfl]
    simp

def same (b : ℕ) (p q : Sum) := decide (p.z = q.z ∧ p.w+q.w < b)
theorem identical (h : Enc x b n p r) (g : Enc x b n q s) (he : same b p q = true) : r = s := by
  simp only [same,decide_eq_true_eq] at he
  have h0 := zero (h.plus (g.times (-1))) (by simpa [add,prod] using he.2)
    (by simp [add,prod,he.1])
  simpa using sub_eq_zero.mp (show r - s = 0 by simpa [sub_eq_add_neg] using h0)
end
end Thomson.G725.Digits
#print axioms Thomson.G725.Digits.identical
