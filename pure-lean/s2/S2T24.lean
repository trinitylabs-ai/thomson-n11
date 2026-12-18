import S2T24Data
import BatchPairYoung
import S2Domain
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Kron Thomson.PairModel
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
theorem t24_pos {p : Configuration 11} {m : ℝ} {e : Edge} (h : Support w p m e) :
    0 ≤ Collection.price (Four.sample p) t24 := by
  refine div_nonneg (Kron.mixed t24_blend ?_) (Nat.cast_nonneg t24.1)
  refine ⟨?_,Four.family_ok h Four.Win73124.ok0 Four.Win73124.ready,trivial⟩
  rw [Kron.sweep p Sq24.chain]
  apply mul_nonneg (by positivity)
  apply Kron.mixed Sq24.mix
  exact ⟨folded h Sq24A.valid Sq24A.folded0 (ordinary w),
    folded h Sq24E.valid Sq24E.folded0 (minor w),
    folded h Sq24G.valid Sq24G.folded0 (determinant w),
    folded h Sq24C.valid Sq24C.folded0 (capped (w:=w) 1023 1250 (by decide +kernel)),
    folded h Sq24S.valid Sq24S.folded0 (capped (w:=w) 283449 500000 (by decide +kernel)), trivial⟩
end Thomson.R731.Sq
#print axioms Thomson.R731.Sq.t24_pos
