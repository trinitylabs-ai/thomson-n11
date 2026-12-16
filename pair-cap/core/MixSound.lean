import MixOps
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Thomson.Mix
open Finset
noncomputable section

/-! A single linearity lemma suffices for any number of tensor modes.
No tensor equality in this file is derived from sampling real arguments. -/

def lin {α : Type} (φ : α → ℝ) (x : ℕ → ℝ) : List α → ℝ
  | [] => 0
  | v::vs => x 0 * φ v + lin φ (fun k => x (k+1)) vs

def vec {α : Type} (ok : α → Prop) (xs : List α) : Prop :=
  xs.length = 12 ∧ ∀ v ∈ xs, ok v

structure Action (α : Type) where
  ok : α → Prop
  zero : α
  axp : Int → α → α → α
  φ : α → ℝ
  valid : ok zero
  vanish : φ zero = 0
  linear : ∀ c x y, ok x → ok y → ok (axp c x y) ∧ φ (axp c x y) = (c:ℝ)*φ x + φ y

def scalar : Action Int where
  ok _ := True
  zero := 0
  axp := ax
  φ c := c
  valid := trivial
  vanish := Int.cast_zero
  linear c x y _ _ := ⟨trivial,by simp [ax]⟩

variable {α : Type}
theorem lin_repl (a : Action α) (x : ℕ → ℝ) (n : ℕ) :
    lin a.φ x (List.replicate n a.zero) = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,lin,a.vanish,ih]

theorem axList_rule (a : Action α) (x : ℕ → ℝ) (c : Int) (vs ws : List α)
    (hn : vs.length = ws.length) (hv : ∀ v ∈ vs, a.ok v) (hw : ∀ w ∈ ws, a.ok w) :
    (axList a.axp c vs ws).length = vs.length ∧
    (∀ v ∈ axList a.axp c vs ws, a.ok v) ∧
    lin a.φ x (axList a.axp c vs ws) = (c:ℝ) * lin a.φ x vs + lin a.φ x ws := by
  induction vs generalizing ws x with
  | nil => cases ws <;> simp_all [lin, axList]
  | cons v vs ih =>
    cases ws with
    | nil => simp at hn
    | cons w ws =>
      simp only [List.length_cons,Nat.succ.injEq] at hn
      have hx := a.linear c v w (hv v (by simp)) (hw w (by simp))
      obtain ⟨e,h,ha⟩ := ih (fun k => x (k+1)) ws hn
        (fun j hj => hv j (List.mem_cons_of_mem _ hj))
        (fun j hj => hw j (List.mem_cons_of_mem _ hj))
      rw [axList]
      refine ⟨by simp [e], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hx.1
        · exact h _ hz
      · rw [lin,lin,lin,hx.2,ha];ring

def lift (a : Action α) (x : ℕ → ℝ) : Action (List α) where
  ok := vec a.ok
  zero := List.replicate 12 a.zero
  axp := axList a.axp
  φ := lin a.φ x
  valid := by
    refine ⟨List.length_replicate,fun v hv => ?_⟩
    exact (List.eq_of_mem_replicate hv).symm ▸ a.valid
  vanish := lin_repl a x 12
  linear c vs ws hv hw := by
    obtain ⟨e,h,ha⟩ := axList_rule a x c vs ws (hv.1.trans hw.1.symm) hv.2 hw.2
    exact ⟨⟨e.trans hv.1,h⟩,ha⟩

def sample (b : V) (k : ℕ) : ℝ := ((b.getD k 0 : Int):ℝ)

theorem comb_eq (a : Action α) (b : V) (vs : List α)
    (hn : b.length = vs.length) (hv : ∀ v ∈ vs, a.ok v) :
    a.ok (comb a.zero a.axp b vs) ∧ a.φ (comb a.zero a.axp b vs) = lin a.φ (sample b) vs := by
  induction b generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨a.valid,a.vanish⟩
    | cons => simp at hn
  | cons c b ih =>
    cases vs with
    | nil => simp at hn
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at hn
      obtain ⟨hk,he⟩ := ih vs hn (fun j hj => hv j (List.mem_cons_of_mem _ hj))
      have hh := a.linear c v _ (hv v (by simp)) hk
      rw [he] at hh
      exact hh

def row (i : Fin 12) : V := Curve.mat.getD i.val []
theorem row_mem (i : Fin 12) : row i ∈ Curve.mat := by decide +revert +kernel
theorem row_size (i : Fin 12) : (row i).length = 12 := by decide +revert +kernel

def Mixed (x : ℕ → ℝ) : Prop :=
  ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ∀ k : ℕ, k < 12 → x k = ∑ i, w i * sample (row i) k

theorem mixture (φ : α → ℝ) (w : Fin 12 → ℝ) (s : Fin 12 → ℕ → ℝ)
    (x : ℕ → ℝ) (vs : List α) (h : ∀ k < vs.length, x k = ∑ i, w i * s i k) :
    lin φ x vs = ∑ i, w i * lin φ (s i) vs := by
  induction vs generalizing x s with
  | nil => simp [lin]
  | cons v vs ih =>
    have he := ih (fun i k => s i (k+1)) (fun k => x (k+1))
      (fun k hk => h (k+1) (by simpa using hk))
    simp only [lin,h 0 (by simp),he,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem mixed_bound (a : Action α) (vs : List α) (x : ℕ → ℝ) (hv : vec a.ok vs)
    (hm : Mixed x) (L : ℝ)
    (h : ∀ b ∈ Curve.mat, a.ok (comb a.zero a.axp b vs) →
         L ≤ a.φ (comb a.zero a.axp b vs)) :
    L ≤ lin a.φ x vs := by
  obtain ⟨w,hpos,h1,he⟩ := hm
  rw [mixture a.φ w (fun i => sample (row i)) x vs (by rw [hv.1]; exact he)]
  refine le_trans (le_of_eq (show L = ∑ i, w i * L by rw [← sum_mul,h1,one_mul])) ?_
  apply sum_le_sum
  intro i _
  obtain ⟨hk,hh⟩ := comb_eq a (row i) vs ((row_size i).trans hv.1.symm) hv.2
  rw [← hh]
  exact mul_le_mul_of_nonneg_left (h _ (row_mem i) hk) (hpos i)

def shape (d : T) := vec (vec (vec (fun _ : Int => True))) d

def eval3 (d : T) (x y z : ℕ → ℝ) := lin (lin (lin scalar.φ z) y) x d

theorem box (d : T) (h : shape d) (L : Int) (pass : test3 d L = true)
    (x y z : ℕ → ℝ) (hx : Mixed x) (hy : Mixed y) (hz : Mixed z) :
    (L:ℝ) ≤ eval3 d x y z := by
  apply mixed_bound (lift (lift scalar z) y) d x h hx
  intro bx bxm hbx
  have hx' := List.all_eq_true.mp pass bx bxm
  apply mixed_bound (lift scalar z) (step3 d bx) y hbx hy
  intro by' bym hby
  have hy' := List.all_eq_true.mp hx' by' bym
  apply mixed_bound scalar (step2 (step3 d bx) by') z hby hz
  intro bz bzm _
  have hfin : L ≤ step1 (step2 (step3 d bx) by') bz :=
    of_decide_eq_true (List.all_eq_true.mp hy' bz bzm)
  exact Int.cast_le.mpr hfin
end
end Thomson.Mix
#print axioms Thomson.Mix.box
