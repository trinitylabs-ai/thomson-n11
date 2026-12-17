import ShellPhysicalSeparation
import ShellPhysicalNativeInt

/-! Transport the rational frame into each literal local pair chart. The
frame and every dyadic are inputs to an integer cross-product check. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Native
open Frame33 Frame33.Native Transfer
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem gpos : 0 < (grid:ℝ) := by norm_num [grid]
theorem dpos (i : Fin 11) : 0 < (den i : ℝ) := by exact_mod_cast den_pos i

theorem p_row (i : Fin 11) (t : Fin 3) :
    N11Shell.P i t = (siteP i t:ℝ) / den i := by
  rw [← Link.chart_center]
  unfold Link.C
  rw [div_eq_div_iff (Link.positive' i t).ne' (dpos i).ne']
  have h := congrArg (fun z : Int => (z:ℝ)) (scaled i t)
  simp only [Int.cast_mul] at h
  rw [← h,siteP,Int.cast_mul]
  ring

theorem t_row (i : Fin 11) (t : Fin 3) (j : Fin 19) :
    Link.T (i,t) j = (siteT i j t:ℝ) / den i := by
  simp only [Link.T,Link.row]
  rw [div_eq_div_iff (Link.positive' i t).ne' (dpos i).ne']
  have h := congrArg (fun z : Int => (z:ℝ)) (scaled i t)
  simp only [Int.cast_mul] at h
  rw [← h,siteT,Int.cast_mul]
  ring

def mat (p : Packet) (k t : Fin 3) := (p.B k t:ℝ) / p.z
def F (p : Packet) (a : Fin 4) (j : Fin 19) := (coeff p a j:ℝ) / grid

theorem zpos {p : Packet} (hp : good p) : 0 < (p.z:ℝ) := by exact_mod_cast hp.2.1.1

theorem orth {p : Packet} (hp : good p) : ColumnsOrthonormal (mat p) := by
  intro k l
  simp only [mat, div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Link.sum_cast]
  rw [hp.2.1.2.2.2.2.1 k l]
  split
  · rw [Int.cast_mul]
    exact div_self (mul_pos (zpos hp) (zpos hp)).ne'
  · simp

theorem coeff_le {p : Packet} (hp : good p) (a : Fin 4) (j : Fin 19) :
    |F p a j| ≤ 1 := by
  have hh : ((coeff p a j).natAbs:ℝ) ≤ (grid.natAbs:ℝ) := by
    exact_mod_cast hp.2.1.2.2.2.2.2 a j
  simpa only [F,abs_div,abs_of_pos gpos,div_le_iff₀ gpos,one_mul,
    Nat.cast_natAbs,Int.cast_abs] using hh

theorem measured {x y z d a b : Int} (hz : 0 < (z:ℝ)) (hd : 0 < (d:ℝ))
    (hb : 0 < (b:ℝ))
    (h : (x * d - y * z).natAbs * b ≤ a * (z*d)) :
    |(x:ℝ)/z - (y:ℝ)/d| ≤ (a:ℝ)/b := by
  have hs := (Int.cast_le (R:=ℝ)).mpr h
  rw [div_sub_div _ _ hz.ne' hd.ne', mul_comm (z:ℝ) (y:ℝ), abs_div,abs_of_pos (mul_pos hz hd),
    div_le_div_iff₀ (mul_pos hz hd) hb]
  simpa only [Int.cast_mul,Int.cast_natCast,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] using hs

theorem center_diff {p : Packet} (hp : good p) {i : Fin 11}
    {c : Fin 3 → Int} {A : Fin 3 → Fin 19 → Int}
    (h : matchesSite p i c A) (k : Fin 3) :
    |lin (mat p) (N11Shell.P i) k - (c k:ℝ)/grid| ≤ 3 / 10^15 := by
  have hz : 0 < ((p.z*den i:Int):ℝ) := by rw [Int.cast_mul]; exact mul_pos (zpos hp) (dpos i)
  have hs := measured (x:=Norm.total fun t => p.B k t * siteP i t) (y:=c k)
    (a:=3) (b:=10^15) hz gpos (by norm_num) (h.1 k)
  simpa only [lin,mat,p_row,div_mul_div_comm,← Finset.sum_div,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,Link.sum_cast] using hs

theorem matrix_diff {p : Packet} (hp : good p) {i : Fin 11}
    {c : Fin 3 → Int} {A : Fin 3 → Fin 19 → Int}
    (h : matchesSite p i c A) (k : Fin 3) (j : Fin 19) :
    |(∑ t, mat p k t * Link.T (i,t) j) - (A k j:ℝ)/(grid:ℝ)^2| ≤ 4 / 10^14 := by
  have hz : 0 < ((p.z*den i:Int):ℝ) := by rw [Int.cast_mul]; exact mul_pos (zpos hp) (dpos i)
  have hd : 0 < ((grid^2:Int):ℝ) := by rw [Int.cast_pow]; exact sq_pos_of_pos gpos
  have hs := measured (x:=Norm.total fun t => p.B k t * siteT i j t) (y:=A k j)
    (a:=4) (b:=10^14) hz hd (by norm_num) (h.2 k j)
  simpa only [mat,t_row,div_mul_div_comm,← Finset.sum_div,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,Link.sum_cast] using hs

theorem l1 {v : Fin 19 → ℝ} (hv : lengthSq v = 1) : ∑ j, |v j| ≤ 5 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |v j|) (fun _ => (1:ℝ))
  unfold lengthSq at hv
  simp only [mul_one,sq_abs,hv,one_pow, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact le_of_sq_le_sq (by linarith only [h]) (by norm_num)

def channel (p : Packet) (v : Fin 19 → ℝ) (a : Fin 4) := ∑ j, F p a j * v j

theorem channel_le {p : Packet} (hp : good p) {v : Fin 19 → ℝ}
    (hv : lengthSq v = 1) (a : Fin 4) : |channel p v a| ≤ 5 := by
  unfold channel
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (l1 hv))
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (coeff_le hp a j)

def linear (A : Fin 3 → Fin 19 → Int) (v : Fin 19 → ℝ) (k : Fin 3) :=
  ∑ j, ((A k j:ℝ) / (grid:ℝ)^2) * v j

theorem tangent_diff {p : Packet} (hp : good p) {i : Fin 11}
    {c : Fin 3 → Int} {A : Fin 3 → Fin 19 → Int}
    (h : matchesSite p i c A) {v : Fin 19 → ℝ} (hv : lengthSq v = 1) (k : Fin 3) :
    |lin (mat p) (N11Shell.tang v i) k - linear A v k| ≤ 2 / 10^13 := by
  have he : lin (mat p) (N11Shell.tang v i) k =
      ∑ j, (∑ t, mat p k t * Link.T (i,t) j) * v j := by
    simp only [lin,← Link.tang_eq,Frame.push,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [he,linear,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (4/10^14) * |v j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (matrix_diff hp h k j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [l1 hv]

end
end Thomson.DelaunayHandoff.ShellPhysical.Native
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.center_diff
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.tangent_diff
