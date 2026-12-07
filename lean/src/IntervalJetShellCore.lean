import IntervalJetCore

/-!
# Interval jets: weighted row sums of the symmetrized variation bound

Computational definitions only (no Mathlib), used by the kernel check of the
outer cube.  `symVar` is the smaller of the two bounds available for a
symmetric matrix entry; `checkWeighted` checks positive weights `a` and
`Σ_j symVar_ij a_j ≤ L a_i` for every row.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

/-- Minimum of two integers by an explicit comparison. -/
def imin (a b : Int) : Int := bif decide (a ≤ b) then a else b

/-- Symmetrized variation bound. -/
def symVar (N : Nat) (Ws : List (List (List Int))) (i j : Nat) : Int :=
  imin (varSum N Ws i j) (varSum N Ws j i)

/-- Positive weights and weighted row sums: for every row `i`,
`0 < a_i` and `Σ_j symVar_ij a_j ≤ L a_i`. -/
def checkWeighted (N : Nat) (Ws : List (List (List Int))) (a : List Int) (L : Int) : Bool :=
  allRange N (fun i => decide (0 < nth 0 a i) &&
    decide (sumRangeInt N (fun j => symVar N Ws i j * nth 0 a j) ≤ L * nth 0 a i))

end IJet
