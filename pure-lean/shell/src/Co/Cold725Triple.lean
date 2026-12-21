import Cold725TripleData
import BatchPairYoung
import S2Domain
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Kron Thomson.PairModel
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
theorem colT_pos {p : Configuration 11} {m : ℝ} {e : Edge} (h : Support w p m e) :
    0 ≤ Collection.price (Four.sample p) colT := by
  refine div_nonneg (Kron.mixed colT_blend ?_) (Nat.cast_nonneg colT.1)
  refine ⟨?_,Four.family_ok h Four.Win72524.ok0 Four.Win72524.ready,trivial⟩
  rw [Kron.sweep p G725T.chain]
  apply mul_nonneg (by positivity)
  apply Kron.mixed G725T.mix
  exact ⟨folded h G725TA.valid G725TA.folded0 (ordinary w),
    folded h G725TE.valid G725TE.folded0 (minor w),
    folded h G725TG.valid G725TG.folded0 (determinant w),
    folded h G725TC.valid G725TC.folded0 (capped (w:=w) 1023 1250 (by decide +kernel)), trivial⟩
end Thomson.R731.Sq
#print axioms Thomson.R731.Sq.colT_pos
