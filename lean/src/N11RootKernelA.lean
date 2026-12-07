import N11RootJets

/-!
# N=11 root: kernel computations — table, tiny cube, center, Banach data, invertibility of U

Each theorem is a closed Boolean computation carried out by the Lean kernel
(`decide +kernel`): no native code, no extra axiom.  The meaning of the
Booleans is proved in the soundness and bridge files.
Written by Claude (advisory).  No `sorry` or `axiom`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet

/-- The 84 frame constants lie in `tableLit`. -/
theorem table_ok : checkTable atomExprs tableLit = true := by decide +kernel

/-- Pair jets over the tiny cube lie in `jetsTinyLit`. -/
theorem tiny_ok : checkTerms false tableLit (boxOf rTiny) terms jetsTinyLit = true := by
  decide +kernel

/-- Pair jets at the center lie in `jetsCenterLit`. -/
theorem center_ok : checkTerms false tableLit (boxOf 0) terms jetsCenterLit = true := by
  decide +kernel

/-- `‖1 - R Hess‖_∞ ≤ 1/2` on the tiny cube. -/
theorem contraction_ok :
    checkContraction N Rinv (hessOf N terms jetsTinyLit) Kfix = true := by decide +kernel

/-- `‖R grad(center)‖_∞ ≤ rTiny / 4`. -/
theorem shift_ok : checkShift N Rinv (gradOf N terms jetsCenterLit) etaFix = true := by
  decide +kernel

/-- `‖1 - U V‖_∞ ≤ 1/2`, hence `U` is invertible. -/
theorem uinv_ok : checkContraction N cong (ptMat N congInv) Kfix = true := by decide +kernel

/-- `Σ U_ij² ≤ Ffix`. -/
theorem frob_ok : checkFrob N cong Ffix = true := by decide +kernel

/-- `2 k F ≤ m` and `0 < k`. -/
theorem k_ok : (decide (2 * kFix * Ffix ≤ mFix * S) && decide (0 < kFix)) = true := by
  decide +kernel

end N11Root

#print axioms N11Root.table_ok
#print axioms N11Root.tiny_ok
#print axioms N11Root.center_ok
#print axioms N11Root.contraction_ok
#print axioms N11Root.shift_ok
#print axioms N11Root.uinv_ok
#print axioms N11Root.frob_ok
#print axioms N11Root.k_ok
