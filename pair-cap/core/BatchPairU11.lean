import BatchPairYoung
import PairModelToJ11Base
import PairModelToJ11Triangle
import PairModelToJ11Strong

-- Begin PairModelProofJ11Base.lean
namespace Thomson.Radix.Kron.J11Base
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w11 p m e) :
    0 ≤ price ((Wire.tape w11) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T11A.valid T11A.folded0 (ordinary w11),
    folded h T11E.valid T11E.folded0 (minor w11), trivial⟩

end
end Thomson.Radix.Kron.J11Base
#print axioms Thomson.Radix.Kron.J11Base.nonneg

-- Begin PairModelProofJ11Triangle.lean
namespace Thomson.Radix.Kron.J11Triangle
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w11 p m e) :
    0 ≤ price ((Wire.tape w11) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T11G.valid T11G.folded0 (determinant w11),
    folded h T11C.valid T11C.folded0 (capped (w:=w11) 1023 1250 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J11Triangle
#print axioms Thomson.Radix.Kron.J11Triangle.nonneg

-- Begin PairModelProofJ11Strong.lean
namespace Thomson.Radix.Kron.J11Strong
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w11 p m e) :
    0 ≤ price ((Wire.tape w11) p e) out := by
  apply paid h claimed chain (by decide +kernel)
  apply mixed mix
  exact ⟨folded h T11S.valid T11S.folded0 (capped (w:=w11) 18 25 (by decide +kernel)), trivial⟩

end
end Thomson.Radix.Kron.J11Strong
#print axioms Thomson.Radix.Kron.J11Strong.nonneg
