import BatchPairYoung
import PairModelSites7
import PairModelSites8
import PairModelSites9
import PairModelSites10
import PairModelSites11
import PairModelSites12
import PairModelContract
import BatchPairFour
import BatchPairPort

-- Begin PairModelProofSites7.lean
namespace Thomson.Radix.Kron.Sites7
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w7 p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D7A.valid D7A.folded0 (ordinary w7),
    folded h D7E.valid D7E.folded0 (minor w7),
    folded h D7G.valid D7G.folded0 (determinant w7), trivial⟩

end
end Thomson.Radix.Kron.Sites7
#print axioms Thomson.Radix.Kron.Sites7.nonneg

-- Begin PairModelProofSites8.lean
namespace Thomson.Radix.Kron.Sites8
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w8 p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D8A.valid D8A.folded0 (ordinary w8),
    folded h D8E.valid D8E.folded0 (minor w8),
    folded h D8G.valid D8G.folded0 (determinant w8), trivial⟩

end
end Thomson.Radix.Kron.Sites8
#print axioms Thomson.Radix.Kron.Sites8.nonneg

-- Begin PairModelProofSites9.lean
namespace Thomson.Radix.Kron.Sites9
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w9 p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D9A.valid D9A.folded0 (ordinary w9),
    folded h D9E.valid D9E.folded0 (minor w9),
    folded h D9G.valid D9G.folded0 (determinant w9), trivial⟩

end
end Thomson.Radix.Kron.Sites9
#print axioms Thomson.Radix.Kron.Sites9.nonneg

-- Begin PairModelProofSites10.lean
namespace Thomson.Radix.Kron.Sites10
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w10 p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D10A.valid D10A.folded0 (ordinary w10),
    folded h D10E.valid D10E.folded0 (minor w10),
    folded h D10G.valid D10G.folded0 (determinant w10), trivial⟩

end
end Thomson.Radix.Kron.Sites10
#print axioms Thomson.Radix.Kron.Sites10.nonneg

-- Begin PairModelProofSites11.lean
namespace Thomson.Radix.Kron.Sites11
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w11 p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D11A.valid D11A.folded0 (ordinary w11),
    folded h D11E.valid D11E.folded0 (minor w11),
    folded h D11G.valid D11G.folded0 (determinant w11), trivial⟩

end
end Thomson.Radix.Kron.Sites11
#print axioms Thomson.Radix.Kron.Sites11.nonneg

-- Begin PairModelProofSites12.lean
namespace Thomson.Radix.Kron.Sites12
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support w12 p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D12A.valid D12A.folded0 (ordinary w12),
    folded h D12E.valid D12E.folded0 (minor w12),
    folded h D12G.valid D12G.folded0 (determinant w12), trivial⟩

end
end Thomson.Radix.Kron.Sites12
#print axioms Thomson.Radix.Kron.Sites12.nonneg

-- Begin PairModelContractSound.lean

namespace Thomson.Radix.B6Arm
open Collection B6 Kron Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000

theorem transfer {x y : ℝ} (h : -x + y = 0) (hy : 0 ≤ y) : 0 ≤ x := by linarith

theorem t_bound {p : Config} {m : ℝ} {e : Edge} (h : Support loose p m e)
    (hy : 0 ≤ price (TX p e) young) :
    0 ≤ price (TX p e) triple := by
  have ht := tested (TX p e) tcollect
  simp only [trows,total,opposite_price] at ht
  exact transfer ht (add_nonneg hy
    (add_nonneg (Port.pos6 h) (add_nonneg (Rest.take6pos h)
      (add_nonneg (Wire.ok6 h) (le_refl _)))))

theorem d_bound {p : Config} {m : ℝ} {e : Edge} (h : Support loose p m e)
    (hd : 0 ≤ price (DX p e) tetra) :
    0 ≤ price (DX p e) localD := by
  have ht := tested (DX p e) dcollect
  simp only [drows,total,opposite_price] at ht
  apply transfer ht
  exact add_nonneg hd (add_nonneg (Sites6.nonneg h) (le_refl _))

end
end Thomson.Radix.B6Arm
#print axioms Thomson.Radix.B6Arm.t_bound
#print axioms Thomson.Radix.B6Arm.d_bound
