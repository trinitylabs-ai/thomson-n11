import GraphStarPacked
namespace Thomson.G725.Digits
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
set_option Elab.async false

def total (l : ℕ) (f : ℕ → ℝ) := ((List.range l).map f).sum
theorem total_succ (n : ℕ) (f : ℕ → ℝ) : total (n+1) f = total n f + f n := by
  simp [total,List.range_succ]

theorem total_plus (n : ℕ) (f g : ℕ → ℝ) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ,ih,total_succ n f,total_succ n g]; ring

def grid (l : ℕ) (f : ℕ → ℕ → ℝ) := total l (fun i => total l (f i))
theorem lower_decomp (n : ℕ) (f : ℕ → ℕ → ℝ) :
    grid n f = total n (fun i => total (i+1)
      (fun j => if i=j then f i i else f i j + f j i)) := by
  induction n with
  | zero => simp [grid,total]
  | succ n ih =>
    unfold grid at *
    have small : total n (fun j => if n = j then f n n else f n j + f j n) =
        total n (f n) + total n (fun j => f j n) := by
      rw [←total_plus]
      unfold total
      refine congrArg List.sum (List.map_congr_left ?_)
      intro j hj
      have := List.mem_range.mp hj
      exact if_neg (by omega)
    rw [total_succ,total_succ n (fun i => total (i+1) _)]
    simp_rw [total_succ n]
    rw [total_plus n (fun i => total n (f i)) (fun i => f i n),ih,small,if_true]
    ring

def mat (n : ℕ) (weight : ℕ → ℕ → ℤ) (a : ℕ → ℕ → Digits.Sum) : Digits.Sum :=
  accum (fun i => linear (fun j => if i = j then weight i j else 2 * weight i j) (a i)
    (List.range (i+1))) (List.range n)
theorem square {x : ℕ → ℝ} {b : ℕ} (n : ℕ) (weight : ℕ → ℕ → ℤ)
    (a : ℕ → ℕ → Digits.Sum) (r : ℕ → ℕ → ℝ)
    (hw : ∀ i j, j ≤ i → i < n → weight i j = weight j i)
    (hr : ∀ i j, j ≤ i → i < n → r i j = r j i)
    (ha : ∀ i j, j ≤ i → i < n → Holds x b (a i j) (r i j)) :
    Holds x b (mat n weight a) (grid n (fun i j => (weight i j:ℝ)*r i j)) := by
  rw [lower_decomp]
  refine accum_ok _ _ _ ?_
  intro i hi
  have ii := List.mem_range.mp hi
  unfold total
  convert linear_ok (x:=x) (b:=b) (List.range (i+1))
    (fun j => if i=j then weight i j else 2*weight i j)
    (a i) (r i) (fun j hj => ha i j (Nat.le_of_lt_succ (List.mem_range.mp hj)) ii) using 1
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  have h := Nat.le_of_lt_succ (List.mem_range.mp hj)
  by_cases e : i = j
  · subst j; simp
  · rw [if_neg e,if_neg e,← hw i j h ii,←hr i j h ii]
    push_cast
    ring
end
end Thomson.G725.Digits
#print axioms Thomson.G725.Digits.square
