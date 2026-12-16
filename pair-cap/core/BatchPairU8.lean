import BatchPairYoung
import PairModelToJ8Base
import PairModelToJ8Triangle
import PairModelToJ8Strong

-- Begin PairModelProofJ8Base.lean
namespace Thomson.Radix.Kron.J8Base
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w8 p m e) :
    0 ≤ price ((Wire.tape w8) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T8A.valid T8A.folded0 (ordinary w8),
    folded h T8E.valid T8E.folded0 (minor w8), trivial⟩

end
end Thomson.Radix.Kron.J8Base
#print axioms Thomson.Radix.Kron.J8Base.nonneg

-- Begin PairModelProofJ8Triangle.lean
namespace Thomson.Radix.Kron.J8Triangle
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w8 p m e) :
    0 ≤ price ((Wire.tape w8) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T8G.valid T8G.folded0 (determinant w8),
    folded h T8C.valid T8C.folded0 (capped (w:=w8) 1023 1250 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J8Triangle
#print axioms Thomson.Radix.Kron.J8Triangle.nonneg

-- Begin PairModelProofJ8Strong.lean
namespace Thomson.Radix.Kron.J8Strong
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w8 p m e) :
    0 ≤ price ((Wire.tape w8) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T8S.valid T8S.folded0 (capped (w:=w8) 31 50 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J8Strong
#print axioms Thomson.Radix.Kron.J8Strong.nonneg
