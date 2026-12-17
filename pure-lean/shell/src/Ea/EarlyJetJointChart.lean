import EarlyJetJointRec
import EarlyJetLocalProof

namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500

theorem link (u : Dir) (i j : S) : Link u i j (channels4 u i j) := by
  have d := dd_pos i j
  have di := den_pos i
  have dj := den_pos j
  constructor
  · simp only [channels4,dotL,run,show ∀ p, row i j 0 p = ll i j p * dd i j by intro p;rfl,
      Int.cast_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    field_simp
  · simp only [channels4,box,center,tangent,run,sum_mul,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    norm_num only [row,if_true,if_false,one_ne_zero,show (1:ℕ) ≠ 2 by decide,
      dd,Int.cast_add,Int.cast_sub,Int.cast_mul]
    field_simp
    <;> ring
  · simp only [channels4,dotR,run,show ∀ p, row i j 2 p = ww i j p * dd i j by intro p;rfl,
      Int.cast_mul,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    field_simp
  · simp only [channels4,box,center,tangent,run,sum_mul,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    norm_num only [row,if_true,if_false,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,
      show (3:ℕ) ≠ 2 by decide,dd,Int.cast_add,Int.cast_sub,Int.cast_mul]
    field_simp
    <;> ring

def signedLocal (f : S → S → List ℕ) (u : Dir) (e : PairRow) :=
  value u (Tables.get e.i e.j).g (f e.i e.j)

theorem price (f : S → S → List ℕ)
    (ha : ∀ e ∈ data, agree e.i e.j (Tables.get e.i e.j) (f e.i e.j))
    {u : Dir} (hu : (∑ p, u p ^ 2) = 1) :
    Packed.total (signedLocal f u) - 55*(3/10^8) ≤
      Collar.H^2 * Packed.total (localFee Tables.get u) := by
  unfold Packed.total
  rw [←fold_mul]
  exact total_bound _ _ fun e he =>
    debit hu (dd_pos e.i e.j) (link u _ _) (ha e he)

end
end Thomson.EarlyJet.Kro.Joint
