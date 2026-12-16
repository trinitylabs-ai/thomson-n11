import FixedRows
namespace Thomson.FixedRows.Unconditional
open Thomson.FixedRows
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Same exact denominator for the two signed arms and any explicit debits.
For D12 the fourth arm is the fully projected harmonic discrepancy including
its constant. The printed L1 is a separate debit. -/
structure Invoice where
  arm0 : Row
  arm1 : Row
  debitNum : Int
  debitDen : Nat
  gt : Int

def Invoice.num (s : Invoice) : Int :=
  numerator s.arm0 s.arm1 * s.debitDen - s.debitNum * denominator s.arm0 s.arm1

def Invoice.den (s : Invoice) : Nat :=
  denominator s.arm0 s.arm1 * s.debitDen

def Invoice.floorOK (s : Invoice) : Prop :=
  0 < s.den ∧ 0 ≤ s.debitNum ∧ 0 < s.gt ∧
    (U15 * 1000000 + s.gt) * s.den ≤ s.num * 10^21 ∧
    s.num * 10^21 < (U15 * 1000000 + s.gt + 1) * s.den
instance (s : Invoice) : Decidable s.floorOK := by unfold Invoice.floorOK; infer_instance

/-- ai,bi are measured in 10^-7, lo,hi in 10^-24. -/
def intervalOK (ai bi lo hi : Nat) : Prop :=
  ai ≤ bi ∧ bi < 10^7 ∧ 0 < lo ∧ lo < hi ∧
    lo^2 ≤ (2*10^7 - 2*bi) * 10^41 ∧ (2*10^7 - 2*ai) * 10^41 ≤ hi^2
instance (ai bi lo hi : Nat) : Decidable (intervalOK ai bi lo hi) := by
  unfold intervalOK
  infer_instance
end Thomson.FixedRows.Unconditional
