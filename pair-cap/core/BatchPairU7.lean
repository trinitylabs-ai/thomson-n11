import BatchPairYoung
import PairModelToJ7Base
import PairModelToJ7Triangle
import PairModelToJ7Strong

-- Begin PairModelProofJ7Base.lean
namespace Thomson.Radix.Kron.J7Base
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w7 p m e) :
    0 ≤ price ((Wire.tape w7) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T7A.valid T7A.folded0 (ordinary w7),
    folded h T7E.valid T7E.folded0 (minor w7), trivial⟩

end
end Thomson.Radix.Kron.J7Base
#print axioms Thomson.Radix.Kron.J7Base.nonneg

-- Begin PairModelProofJ7Triangle.lean
namespace Thomson.Radix.Kron.J7Triangle
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w7 p m e) :
    0 ≤ price ((Wire.tape w7) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T7G.valid T7G.folded0 (determinant w7),
    folded h T7C.valid T7C.folded0 (capped (w:=w7) 1023 1250 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J7Triangle
#print axioms Thomson.Radix.Kron.J7Triangle.nonneg

-- Begin PairModelProofJ7Strong.lean
namespace Thomson.Radix.Kron.J7Strong
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w7 p m e) :
    0 ≤ price ((Wire.tape w7) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T7S.valid T7S.folded0 (capped (w:=w7) 3 5 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J7Strong
#print axioms Thomson.Radix.Kron.J7Strong.nonneg
