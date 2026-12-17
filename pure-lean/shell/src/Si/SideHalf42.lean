import SideHalfInt42
import BatchParity
import SideCopySign

namespace Thomson.Frame33.Parity.SideHalf
open Finset Norm PoseData Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000

def price (j : C) : ℝ := (v22.getD j.val 0 : Int) / (2^22:ℝ)
def side (x : V19) : ℝ := 41/100 - 16/21 * Literal.SideCopy.lin price x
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

theorem window (k : Fin 5) (j : Fin 4) :
    let w := Literal.tightThreshold (Literal.SideCopy.slot k j)
    0 ≤ w ∧ (16/21:ℝ) * (RootCover.grid 50 16 (k.val+1)/(8/25)) * (w+1/100000) ≤ 41/100 := by
  let t := tightCost (Literal.SideCopy.slot k j)
  have hp : (0:ℝ) ≤ t := by exact_mod_cast (windows k j).1
  have hc : (34+2*(k.val:ℝ))*((t:ℝ)+10^8)*100 ≤ 42 * 41 * 10^13 :=
    by exact_mod_cast (windows k j).2
  change 0 ≤ (t:ℝ)/10^13 ∧ _
  constructor
  · exact div_nonneg hp (by norm_num)
  · change (16/21:ℝ) * (RootCover.grid 50 16 (k.val+1)/(8/25)) * ((t:ℝ)/10^13+1/100000) ≤ _
    unfold RootCover.grid
    push_cast
    linarith only [hc]

theorem nonnegative {x : V19} {r : ℝ} (hx : lengthSq x = 1)
    (hc : Literal.Cone r (Frame.push (A change) x)) (k : Fin 5)
    (hl : RootCover.grid 50 16 k.val ≤ r)
    (hr : r ≤ RootCover.grid 50 16 (k.val+1)) (s : D) :
    0 ≤ side (sign change s (fun j => r/(8/25)*x j)) := by
  have hr0 : 0 ≤ r := le_trans (by unfold RootCover.grid; positivity) hl
  have ht := Literal.SideCopy.nonpos hc k hl hr (poseId s)
  change Literal.SideCopy.lin (Literal.vec (witness s)) (Frame.push (A change) x) -
    Literal.tightThreshold (Literal.SideCopy.slot k (poseId s)) ≤ 0 at ht
  have he := error hx s
  have hw := window k (poseId s)
  have hcap : Literal.SideCopy.lin price (sign change s x) ≤
      Literal.tightThreshold (Literal.SideCopy.slot k (poseId s)) + 1/100000 :=
    by linarith only [ht,he]
  have hscale : Literal.SideCopy.lin price (sign change s (fun j => r/(8/25)*x j)) =
      r/(8/25) * Literal.SideCopy.lin price (sign change s x) := by
    simp only [Literal.SideCopy.lin,sign,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [side,sub_nonneg,hscale,← mul_assoc]
  refine le_trans ?_ hw.2
  exact (mul_le_mul_of_nonneg_left hcap (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hr (by norm_num)) (by norm_num))
        (add_nonneg hw.1 (by norm_num)))
end
end Thomson.Frame33.Parity.SideHalf
#print axioms Thomson.Frame33.Parity.SideHalf.nonnegative
