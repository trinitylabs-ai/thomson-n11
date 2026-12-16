import BatchPairYoung
import PairModelToJ12Base
import PairModelToJ12Triangle

-- Begin PairModelProofJ12Base.lean
namespace Thomson.Radix.Kron.J12Base
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w12 p m e) :
    0 ≤ price ((Wire.tape w12) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T12A.valid T12A.folded0 (ordinary w12),
    folded h T12E.valid T12E.folded0 (minor w12), trivial⟩

end
end Thomson.Radix.Kron.J12Base
#print axioms Thomson.Radix.Kron.J12Base.nonneg

-- Begin PairModelProofJ12Triangle.lean
namespace Thomson.Radix.Kron.J12Triangle
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w12 p m e) :
    0 ≤ price ((Wire.tape w12) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T12G.valid T12G.folded0 (determinant w12),
    folded h T12C.valid T12C.folded0 (capped (w:=w12) 1023 1250 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J12Triangle
#print axioms Thomson.Radix.Kron.J12Triangle.nonneg
