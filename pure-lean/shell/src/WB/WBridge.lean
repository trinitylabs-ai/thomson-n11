import WBound
import W1298
import PWitness
import BoxCheck725

namespace Wide
open Anchor725 Thomson.Graph18.Joined.Envelope725
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
theorem geoValid {x y z : ℝ} (h : Box725.feasible x y z) : 0 ≤ geo x y z := by
  unfold Box725.feasible Box725.gap0 at h
  norm_num [top,bottom,geo,Anchor725.D,Box725.lowh] at h ⊢
  linarith only [h]

def Checked (a : A) (s : PFrame.Domain) :=
  ∀ x y z : ℝ, s.has x y z → Box725.feasible x y z → 0 ≤ Delta a x y z

theorem fromGoal {a : A} {s : PFrame.Domain} {L : Nat} (h : Goal a s L) : Checked a s := by
  intro x y z hs hf
  have p := h x y z hs (.inr (geoValid hf))
  unfold result at p
  unfold Delta
  simp only [beq_iff_eq] at p
  exact p

theorem full {a : A} {s : PFrame.Domain} (h : Goal a s 0) :
    ∀ x y z : ℝ, s.has x y z → 0 ≤ Delta a x y z := by
  intro x y z hs
  have p := h x y z hs (.inl rfl)
  unfold result at p
  unfold Delta
  simp only [beq_iff_eq] at p
  exact p

theorem pass1298 : Checked W1298.row W1298.src := fromGoal (sound W1298.verified)
theorem pass773 : Checked PSide773.row PSide773.src := by
  intro x y z hs _
  have hp := PWitness.a773 x y z hs
  have hm : PSide773.row.mode = 0 := rfl
  have he : PSide773.row.fee = 0 := rfl
  simp only [Delta, allowance, hm, he, Int.cast_zero, zero_div, zero_add,
    Nat.zero_ne_one, if_false]
  exact sub_nonneg.mpr hp
end
end Wide
#print axioms Wide.geoValid
#print axioms Wide.fromGoal
#print axioms Wide.full
#print axioms Wide.pass1298
#print axioms Wide.pass773
