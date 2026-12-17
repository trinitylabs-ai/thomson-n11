import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import PrismWalk

-- PrismSharp

/-! Recover arbitrary functions on a sparse support from three projections.
At layer k only the residual of its owner is charged to an address. The
other two projections may have collisions. Exact powers and symmetry are
not assumed in this lemma. In particular there is no probabilistic test. -/
namespace Thomson.Prism
open Finset
noncomputable section
set_option maxHeartbeats 1200000

abbrev I := Fin 3
structure Atlas (X : Type) where
  addr : I → X → ℕ
  level : X → ℕ
  pick : X → I
  lower : ∀ x y, addr (pick x) x = addr (pick x) y → x = y ∨ level x < level y

variable {X : Type} (A : Atlas X)
def Owner (k : ℕ) (i : I) (n : ℕ) (x : X) : Prop :=
  A.level x = k ∧ A.pick x = i ∧ A.addr i x = n

open Classical in
def step (k : ℕ) (g : X → ℝ) (i : I) (n : ℕ) : ℝ :=
  if h : ∃ x, Owner A k i n x then g h.choose else 0

theorem step_bound (k : ℕ) (g : X → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, |g x| ≤ a) (i : I) (n : ℕ) : |step A k g i n| ≤ a := by
  unfold step
  split
  · exact hg _
  · simpa using ha

theorem step_hit (k : ℕ) (g : X → ℝ) (y : X) (hy : A.level y ≤ k) (i : I) :
    step A k g i (A.addr i y) = if A.level y = k ∧ A.pick y = i then g y else 0 := by
  unfold step
  split
  next h =>
    obtain ⟨h₁,h₂,h₃⟩ := h.choose_spec
    have h₄ := A.lower h.choose y (by rw [h₂]; exact h₃)
    have he := h₄.resolve_right (not_lt.mpr (by rw [h₁]; exact hy))
    have htrue : A.level y = k ∧ A.pick y = i := ⟨(congrArg A.level he).symm.trans h₁, (congrArg A.pick he).symm.trans h₂⟩
    exact (congrArg g he).trans (if_pos htrue).symm
  next h =>
    exact (if_neg (fun hy' => h ⟨y,hy'.1,hy'.2,rfl⟩)).symm

def price (t : I → ℕ → ℝ) (x : X) : ℝ := ∑ i, t i (A.addr i x)

theorem represent (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (k : ℕ) :
    ∃ t : I → ℕ → ℝ, (∀ i n, |t i n| ≤ (2:ℝ)^k-1) ∧
      ∀ x, A.level x < k → price A t x = f x := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, by simp, fun x hx => (Nat.not_lt_zero _ hx).elim⟩
  | succ k ih =>
    obtain ⟨t,ht,hx⟩ := ih
    let g := fun x => f x - price A t x
    refine ⟨fun i n => t i n + step A k g i n,?_,?_⟩
    · intro i n
      change |t i n + step A k g i n| ≤ _
      unfold step
      split
      next h =>
        let x := h.choose
        have hn : A.addr i x = n := h.choose_spec.2.2
        have hsum : price A t x = t i n + ∑ j ∈ univ.erase i, t j (A.addr j x) := by
          rw [price,← add_sum_erase univ _ (mem_univ i), hn]
        have he : t i n + g x = f x - ∑ j ∈ univ.erase i, t j (A.addr j x) := by
          dsimp [g]
          rw [hsum]
          ring
        rw [he,pow_succ]
        have hu : |∑ j ∈ univ.erase i, t j (A.addr j x)| ≤ 2*((2:ℝ)^k-1) := by
          apply le_trans (abs_sum_le_sum_abs _ _)
          have hh := sum_le_sum (s:=univ.erase i) fun j _ => ht j (A.addr j x)
          simpa [I,card_erase_of_mem (mem_univ i),mul_sub] using hh
        exact (abs_sub _ _).trans (by linarith [hf x])
      next =>
        rw [add_zero,pow_succ]
        linarith [ht i n, show 0 ≤ (2:ℝ)^k by positivity]
    · intro y hy
      have hy' := Nat.le_of_lt_succ hy
      simp only [price,sum_add_distrib,step_hit A k g y hy']
      rcases Nat.eq_or_lt_of_le hy' with h|h
      · simp [h,g,price,Finset.sum_ite_eq]
      · simpa [h.ne,price] using hx y h

end
end Thomson.Prism
#print axioms Thomson.Prism.represent

-- PrismAtlas

namespace Thomson.Prism.Route
noncomputable section
set_option maxHeartbeats 1400000

abbrev X := {x : Word // valid x}
def rank (a : Book) (x : Word) : ℕ :=
  min (get a 0 x % 16) (min (get a 1 x % 16) (get a 2 x % 16))

theorem choice (a : Book) (x : Word) : ∃ i, get a i x % 16 = rank a x := by
  unfold rank
  rw [min_def]
  split
  · exact ⟨0,rfl⟩
  · rw [min_def]
    split
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem r_limit {a : Book} (ha : audit a = true) {x : Word} (hx : valid x) :
    rank a x < a.rounds := by
  have h := audit_ok ha hx
  simp only [hit,ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem equal_code {a : Book} (ha : audit a = true) {x : Word} (hx : valid x)
    (i : I) (hr : get a i x % 16 ≤ rank a x) : get a i x / 16 = token x := by
  have h := audit_ok ha hx
  simp only [hit,ok,Bool.and_eq_true] at h
  have hc : noCollision (rank a x) (token x) (get a i x) = true := by
    rcases ((by decide +kernel : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i) with rfl|rfl|rfl
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  simpa [noCollision,Nat.not_lt.mpr hr] using hc

theorem tie {a : Book} (ha : audit a = true) (x y : X) {i : I}
    (hi : get a i x.val % 16 = rank a x.val)
    (he : hash a i x.val = hash a i y.val) :
    x = y ∨ rank a y.val < rank a x.val := by
  have h : get a i x.val = get a i y.val := by simp only [get,he]
  by_cases hlt : rank a y.val < rank a x.val
  · exact Or.inr hlt
  apply Or.inl
  apply Subtype.ext
  apply unique (x.property.1.trans y.property.1.symm)
  calc
    _ = get a i x.val / 16 := (equal_code ha x.property i hi.le).symm
    _ = get a i y.val / 16 := by rw [h]
    _ = _ := equal_code ha y.property i (by rw [← h,hi]; exact le_of_not_gt hlt)

def plan {a : Book} (ha : audit a = true) : Atlas X where
  addr i x := hash a i x.val
  level x := a.rounds-1-rank a x.val
  pick x := (choice a x.val).choose
  lower x y he := by
    rcases tie ha x y (choice a x.val).choose_spec he with h|h
    · exact Or.inl h
    · right
      have hx := r_limit ha x.property
      omega

theorem decompose {a : Book} (ha : audit a = true)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ g : I → ℕ → ℝ, (∀ i j, |g i j| ≤ (2:ℝ)^a.rounds - 1) ∧
    ∀ x : X, (∑ i : I, g i (hash a i x.val)) = f x := by
  obtain ⟨t,ht,hf'⟩ := represent (plan ha) f hf a.rounds
  exact ⟨t,ht,fun x => hf' x (by
    have hx := r_limit ha x.property
    change a.rounds - 1 - rank a x.val < a.rounds
    omega)⟩

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.decompose
