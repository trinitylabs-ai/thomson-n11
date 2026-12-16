import Scalar
namespace Thomson.Price13.Poly
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def narrow : List ℕ := [0, 5, 7, 11, 78, 83, 85, 96]
def more : ℕ → Tree
  | 1 => .leaf
  | 2 => (.split .leaf (.split .leaf (.split (.split .leaf .leaf) (.split (.split .leaf (.split .leaf (.split .leaf .leaf))) (.split (.split (.split .leaf .leaf) .leaf) .leaf)))))
  | 4 => .leaf
  | 9 => .leaf
  | 12 => .leaf
  | 14 => (.split .leaf .leaf)
  | 15 => .leaf
  | 17 => .leaf
  | 18 => (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))
  | 19 => (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))
  | 21 => .leaf
  | 22 => .leaf
  | 25 => .leaf
  | 30 => .leaf
  | 33 => .leaf
  | 45 => .leaf
  | 49 => .leaf
  | 51 => (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf (.split .leaf .leaf)))))))
  | 60 => .leaf
  | 64 => .leaf
  | 66 => .leaf
  | 80 => .leaf
  | 90 => .leaf
  | 94 => (.split .leaf .leaf)
  | _ => .leaf

def extension (k : ℕ) : Prop :=
  let e := rates.others.getD k default
  let P := clear (surplus e)
  (e.low = -den ∨ (e.low < den ∧ test P (-den) e.low (more k) = true)) ∧
  (k ∈ narrow ∨ e.high = 1334526 ∨ test P e.high 1334526 (more k) = true)
instance (k : ℕ) : Decidable (extension k) := by unfold extension; dsimp only; infer_instance
theorem wider : ∀ k < 97, extension k := by decide +kernel
end Thomson.Price13.Poly
#print axioms Thomson.Price13.Poly.wider
