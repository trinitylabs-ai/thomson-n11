import SideExtraInt
import BatchParity
import SideCopySign

namespace Thomson.Frame33.Parity.SideExtra
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000

def price (j : C) : ℝ := (v22.getD j.val 0 : Int) / (2^22:ℝ)
def defect (s : D) (j : C) : ℝ :=
  price j * delta s (change.parity j) -
    ∑ i, Literal.vec (witness s) i * A change i j

theorem denom_pos (s : D) : (0:ℝ) < den s := by
  have hv : (0:ℝ) < (witness s).v := by exact_mod_cast (bound s).1
  have hn : (0:ℝ) < change.den := by exact_mod_cast normal.1
  simp only [den,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  exact mul_pos (mul_pos (by norm_num) hv) hn

theorem cast_defect (s : D) (j : C) :
    (residue s j:ℝ) = den s * defect s j := by
  have hv : (0:ℝ) < (witness s).v := by exact_mod_cast (bound s).1
  have hn : (0:ℝ) < change.den := by exact_mod_cast normal.1
  simp only [residue,den,defect,price,Literal.vec,A,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Link.sum_cast,mul_sub,mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by field_simp

theorem total_defect (s : D) : ∑ j, |defect s j| ≤ 1/100000 := by
  have hh : (100000:ℝ) * (total (fun j => absZ (residue s j)) : ℝ) ≤ den s :=
    by exact_mod_cast (bound s).2
  have hp := denom_pos s
  simp only [Link.sum_cast,abs_cast,cast_defect,abs_mul,abs_of_pos hp,← mul_sum] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

theorem error {x : V19} (hx : lengthSq x = 1) (s : D) :
    Literal.SideCopy.lin price (sign change s x) -
      Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) ≤ 1/100000 := by
  have h : Literal.SideCopy.lin price (sign change s x) -
      Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x)
      = ∑ j, defect s j * x j := by
    simp only [Literal.SideCopy.lin,sign,Frame.push,defect,mul_sum,sub_mul,sum_mul,← mul_assoc]
    rw [sum_sub_distrib]
    congr 1
    exact sum_comm
  rw [h]
  refine (sum_le_sum ?_).trans (total_defect s)
  intro j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (le_of_sq_le_sq
    (by rw [sq_abs,one_pow]; exact (single_le_sum (fun k _ => sq_nonneg (x k))
      (mem_univ j)).trans_eq hx) zero_le_one)

end
end Thomson.Frame33.Parity.SideExtra
#print axioms Thomson.Frame33.Parity.SideExtra.error
