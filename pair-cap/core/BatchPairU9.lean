import BatchPairYoung
import PairModelToJ9Base
import PairModelToJ9Triangle
import PairModelToJ9Strong

-- Begin PairModelProofJ9Base.lean
namespace Thomson.Radix.Kron.J9Base
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w9 p m e) :
    0 ≤ price ((Wire.tape w9) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T9A.valid T9A.folded0 (ordinary w9),
    folded h T9E.valid T9E.folded0 (minor w9), trivial⟩

end
end Thomson.Radix.Kron.J9Base
#print axioms Thomson.Radix.Kron.J9Base.nonneg

-- Begin PairModelProofJ9Triangle.lean
namespace Thomson.Radix.Kron.J9Triangle
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w9 p m e) :
    0 ≤ price ((Wire.tape w9) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T9G.valid T9G.folded0 (determinant w9),
    folded h T9C.valid T9C.folded0 (capped (w:=w9) 1023 1250 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J9Triangle
#print axioms Thomson.Radix.Kron.J9Triangle.nonneg

-- Begin PairModelProofJ9Strong.lean
namespace Thomson.Radix.Kron.J9Strong
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w9 p m e) :
    0 ≤ price ((Wire.tape w9) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T9S.valid T9S.folded0 (capped (w:=w9) 16 25 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J9Strong
#print axioms Thomson.Radix.Kron.J9Strong.nonneg
