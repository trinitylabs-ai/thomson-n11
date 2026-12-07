import FormalSpec
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Universal sphere identities and the finite maximal-anchor reduction.
These lemmas have no optimizer or certificate assumptions. -/
namespace Thomson

def dot (a b : Fin 3 → ℝ) : ℝ := ∑ k, a k * b k

theorem dot_comm (a b : Fin 3 → ℝ) : dot a b = dot b a := by
  simp [dot, mul_comm]

theorem sqDistance_comm (a b : Fin 3 → ℝ) : sqDistance a b = sqDistance b a := by
  unfold sqDistance
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sqDistance_nonneg (a b : Fin 3 → ℝ) : 0 ≤ sqDistance a b := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqDistance_pos {a b : Fin 3 → ℝ} (hne : a ≠ b) : 0 < sqDistance a b := by
  have hn := sqDistance_nonneg a b
  by_contra! h
  have hz : sqDistance a b = 0 := le_antisymm h hn
  have terms := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) =>
      sq_nonneg (a k - b k))).mp hz
  apply hne
  funext k
  have hk := terms k (Finset.mem_univ k)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk)

theorem sqDistance_eq_two_sub_dot {a b : Fin 3 → ℝ}
    (ha : (∑ k, (a k)^2) = 1) (hb : (∑ k, (b k)^2) = 1) :
    sqDistance a b = 2 - 2 * dot a b := by
  simp only [sqDistance, dot, Fin.sum_univ_succ, Fin.sum_univ_zero] at *
  nlinarith

theorem dot_bounds {a b : Fin 3 → ℝ}
    (ha : (∑ k, (a k)^2) = 1) (hb : (∑ k, (b k)^2) = 1) :
    -1 ≤ dot a b ∧ dot a b ≤ 1 := by
  have hd := sqDistance_nonneg a b
  rw [sqDistance_eq_two_sub_dot ha hb] at hd
  have hp : 0 ≤ ∑ k : Fin 3, (a k + b k)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero] at *
  constructor <;> nlinarith

theorem dot_lt_one {a b : Fin 3 → ℝ}
    (ha : (∑ k, (a k)^2) = 1) (hb : (∑ k, (b k)^2) = 1) (hne : a ≠ b) :
    dot a b < 1 := by
  have hd := sqDistance_pos hne
  rw [sqDistance_eq_two_sub_dot ha hb] at hd
  linarith

def anchorScore {n : ℕ} (p : Configuration n) (i : Fin n) : ℝ :=
  ∑ j, if i = j then 0 else (dot (p i) (p j))^2

theorem exists_maximal_anchor {n : ℕ} (p : Configuration (n+1)) :
    ∃ a, ∀ i, anchorScore p i ≤ anchorScore p a := by
  obtain ⟨a, _, h⟩ := Finset.exists_max_image Finset.univ (anchorScore p)
    Finset.univ_nonempty
  exact ⟨a, fun i => h i (Finset.mem_univ i)⟩

theorem sphere_reindex {n : ℕ} (p : Configuration n) (e : Equiv.Perm (Fin n))
    (hp : OnUnitSphere p) : OnUnitSphere (p ∘ e) := by
  intro i
  exact hp (e i)

theorem noCollisions_reindex {n : ℕ} (p : Configuration n) (e : Equiv.Perm (Fin n))
    (hp : NoCollisions p) : NoCollisions (p ∘ e) := by
  intro i j hij heq
  exact hp (e i) (e j) (fun h => hij (e.injective h)) heq

end Thomson
