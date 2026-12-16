import BatchPairYoung
import PairModelToJ6Young
import BatchPairLocal3

-- Begin PairModelProofJ6Young.lean
namespace Thomson.Radix.Kron.J6Young
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support loose p m e) :
    0 ≤ price (B6.TX p e) out := by
  apply paid (w:=wB) h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T6A.valid T6A.folded0 (ordinary loose),
    folded h T6E.valid T6E.folded0 (minor loose),
    folded h T6G.valid T6G.folded0 (determinant loose),
    folded h T6C.valid T6C.folded0 (capped (w:=loose) 1023 1250 (by decide +kernel)),
    folded h T6S.valid T6S.folded0 (capped (w:=loose) 29 50 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J6Young
#print axioms Thomson.Radix.Kron.J6Young.nonneg

-- Begin PairModelCompleteT.lean

namespace Thomson.Radix.B6Arm
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection

theorem triple_nonnegative {p : Config} {m : ℝ} {e : Edge} (h : Support loose p m e) :
    0 ≤ price (B6.TX p e) B6.triple := t_bound h (Kron.J6Young.nonneg h)

end Thomson.Radix.B6Arm
#print axioms Thomson.Radix.B6Arm.triple_nonnegative
