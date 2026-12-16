import BatchPairYoung
import PairModelToJ10Base
import PairModelToJ10Triangle
import PairModelToJ10Strong

-- Begin PairModelProofJ10Base.lean
namespace Thomson.Radix.Kron.J10Base
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w10 p m e) :
    0 ≤ price ((Wire.tape w10) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T10A.valid T10A.folded0 (ordinary w10),
    folded h T10E.valid T10E.folded0 (minor w10), trivial⟩

end
end Thomson.Radix.Kron.J10Base
#print axioms Thomson.Radix.Kron.J10Base.nonneg

-- Begin PairModelProofJ10Triangle.lean
namespace Thomson.Radix.Kron.J10Triangle
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w10 p m e) :
    0 ≤ price ((Wire.tape w10) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T10G.valid T10G.folded0 (determinant w10),
    folded h T10C.valid T10C.folded0 (capped (w:=w10) 1023 1250 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J10Triangle
#print axioms Thomson.Radix.Kron.J10Triangle.nonneg

-- Begin PairModelProofJ10Strong.lean
namespace Thomson.Radix.Kron.J10Strong
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w10 p m e) :
    0 ≤ price ((Wire.tape w10) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T10S.valid T10S.folded0 (capped (w:=w10) 17 25 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J10Strong
#print axioms Thomson.Radix.Kron.J10Strong.nonneg
