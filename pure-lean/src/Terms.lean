import PriceFive
namespace Thomson.Price13.Block

structure Column where
  w : ℕ
  v : List ℤ
structure Witness where
  D : ℤ
  vs : List Column

def totalZ (i j : ℕ) : List Column → ℤ
  | [] => 0
  | t :: ts => (t.w:ℤ) * (t.v.getD i 0 * t.v.getD j 0) + totalZ i j ts

def Pass (n : ℕ) (M : ℕ → ℕ → ℤ) (w : Witness) : Prop :=
  0 < w.D ∧ ∀ i < n, ∀ j < n, w.D * M i j = totalZ i j w.vs
instance (n : ℕ) (M : ℕ → ℕ → ℤ) (w : Witness) : Decidable (Pass n M w) := by
  unfold Pass; infer_instance

def fullM (k i j : ℕ) : ℤ := (globalRow rates i j).getD k 0 +
  if i = j then rates.globalShift.getD k 0 else 0
def starM (k i j : ℕ) : ℤ :=
  (if i ≠ j then rates.star01 else if i = 0 then rates.star00 else rates.star11).getD k 0 +
  if i = j then rates.starShift.getD k 0 else 0
theorem positive_shifts :
    (∀ k < 8, 0 ≤ rates.globalShift.getD k 0) ∧
    (∀ k < 8, 0 ≤ rates.starShift.getD k 0) := by decide +kernel
end Thomson.Price13.Block
