import ShellPhysicalNativeMatrix
/-! Be explicit about the square root. The floor dyadic is a witness for
the comparison, not a replacement for the square root in the model. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Native
open Frame33 Frame33.Native Transfer
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

def cos0 (p : Packet) := (p.c:ℝ)/grid
def sin0 (p : Packet) := Real.sqrt (1 - cos0 p ^ 2)
def floorS (p : Packet) := (p.s:ℝ)/grid

def leftP : Fin 3 → ℝ := three 1 0 0
def rightP (p : Packet) : Fin 3 → ℝ := three (cos0 p) (sin0 p) 0
def leftT (p : Packet) (v : Fin 19 → ℝ) : Fin 3 → ℝ :=
  three 0 (channel p v 0) (channel p v 1)
def rightT (p : Packet) (v : Fin 19 → ℝ) : Fin 3 → ℝ :=
  three (sin0 p * channel p v 2) (-(cos0 p * channel p v 2)) (channel p v 3)

def leftX (p : Packet) (v : Fin 19 → ℝ) (r : ℝ) :=
  expRow leftP (fun k => r * leftT p v k)
def rightX (p : Packet) (v : Fin 19 → ℝ) (r : ℝ) :=
  expRow (rightP p) (fun k => r * rightT p v k)

def modelDot (p : Packet) (v : Fin 19 → ℝ) (r : ℝ) :=
  dot (leftX p v r) (rightX p v r)

theorem trig {p : Packet} (hp : good p) :
    cos0 p ^ 2 + sin0 p ^ 2 = 1 ∧ |floorS p - sin0 p| ≤ 1 / (grid:ℝ) := by
  have hs : (0:ℝ) ≤ p.s := by exact_mod_cast hp.2.1.2.1
  have hd : (p.s:ℝ)^2 ≤ (grid:ℝ)^2 - (p.c:ℝ)^2 := by
    exact_mod_cast hp.2.1.2.2.1
  have he : (grid:ℝ)^2 - (p.c:ℝ)^2 ≤ ((p.s:ℝ)+1)^2 := by
    exact_mod_cast hp.2.1.2.2.2.1
  have lo : floorS p ^ 2 ≤ 1 - cos0 p ^ 2 := by
    rw [floorS,cos0,div_pow,div_pow,le_sub_iff_add_le,← add_div,div_le_iff₀ (sq_pos_of_pos gpos)]
    linarith only [hd]
  have hi : 1 - cos0 p ^ 2 ≤ (floorS p + 1/(grid:ℝ))^2 := by
    rw [floorS,cos0,← add_div,div_pow,div_pow,sub_le_iff_le_add,← add_div,
      le_div_iff₀ (sq_pos_of_pos gpos)]
    linarith only [he]
  have sq : sin0 p ^ 2 = 1 - cos0 p ^ 2 :=
    Real.sq_sqrt ((sq_nonneg _).trans lo)
  have h1 : floorS p ≤ sin0 p :=
    le_of_sq_le_sq (lo.trans_eq sq.symm) (Real.sqrt_nonneg _)
  have h2 := le_of_sq_le_sq (sq.trans_le hi)
    (add_nonneg (div_nonneg hs gpos.le) (one_div_nonneg.mpr gpos.le))
  exact ⟨by linarith only [sq],by rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith only [h2]⟩

theorem left_unit : ∑ k, leftP k ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  change (1:ℝ)^2 + 0^2 + 0^2 = 1
  norm_num

theorem right_unit {p : Packet} (hp : good p) : ∑ k, rightP p k ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  change cos0 p ^ 2 + sin0 p ^ 2 + 0^2 = 1
  linarith only [(trig hp).1]

theorem linear_scaled (p : Packet) (v : Fin 19 → ℝ) (a : Fin 4) (z : Int) :
    (∑ j, ((z * coeff p a j:Int):ℝ)/(grid:ℝ)^2*v j) = (z:ℝ)/grid * channel p v a := by
  rw [channel,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul,F];ring

theorem linear_grid (p : Packet) (v : Fin 19 → ℝ) (a : Fin 4) :
    (∑ j, ((grid * coeff p a j:Int):ℝ)/(grid:ℝ)^2*v j) = channel p v a := by
  rw [linear_scaled,div_self gpos.ne',one_mul]

theorem linear_left (p : Packet) (v : Fin 19 → ℝ) :
    linear (leftV p) v = leftT p v := by
  funext k
  fin_cases k
  · change (∑ j, ((0:Int):ℝ)/(grid:ℝ)^2*v j) = 0
    simp
  · exact linear_grid p v 0
  · exact linear_grid p v 1

theorem linear_right (p : Packet) (v : Fin 19 → ℝ) :
    linear (rightV p) v =
      three (floorS p * channel p v 2) (-(cos0 p * channel p v 2)) (channel p v 3) := by
  funext k
  fin_cases k
  · exact linear_scaled p v 2 p.s
  · change (∑ j, ((-(p.c * coeff p 2 j):Int):ℝ)/(grid:ℝ)^2*v j) = -((p.c:ℝ)/grid * channel p v 2)
    simp only [Int.cast_neg,neg_div,neg_mul,Finset.sum_neg_distrib,linear_scaled]
  · exact linear_grid p v 3

theorem left_center {p : Packet} (hp : good p) (k : Fin 3) :
    |lin (mat p) (N11Shell.P p.i) k - leftP k| ≤ 4 / 10^15 := by
  have he : (leftC k:ℝ)/(grid:ℝ) = leftP k := by
    fin_cases k
    · exact div_self gpos.ne'
    · change ((0:Int):ℝ)/grid = 0; simp
    · change ((0:Int):ℝ)/grid = 0; simp
  have h := center_diff hp hp.2.2.1 k
  rw [he] at h
  exact h.trans (by norm_num)

theorem right_center {p : Packet} (hp : good p) (k : Fin 3) :
    |lin (mat p) (N11Shell.P p.j) k - rightP p k| ≤ 4 / 10^15 := by
  have he : |(rightC p k:ℝ)/(grid:ℝ) - rightP p k| ≤ 1/(grid:ℝ) := by
    fin_cases k
    · change |cos0 p - cos0 p| ≤ 1/(grid:ℝ)
      rw [sub_self,abs_zero]
      exact one_div_nonneg.mpr gpos.le
    · exact (trig hp).2
    · change |((0:Int):ℝ)/grid - 0| ≤ 1/(grid:ℝ)
      simp [grid]
  have h := center_diff hp hp.2.2.2 k
  exact (abs_sub_le _ _ _).trans ((add_le_add h he).trans (by norm_num [grid]))

theorem left_motion {p : Packet} (hp : good p) {v : Fin 19 → ℝ}
    (hv : lengthSq v = 1) (k : Fin 3) :
    |lin (mat p) (N11Shell.tang v p.i) k - leftT p v k| ≤ 201/10^15 := by
  rw [← linear_left]
  exact (tangent_diff hp hp.2.2.1 hv k).trans (by norm_num)

theorem right_motion {p : Packet} (hp : good p) {v : Fin 19 → ℝ}
    (hv : lengthSq v = 1) (k : Fin 3) :
    |lin (mat p) (N11Shell.tang v p.j) k - rightT p v k| ≤ 201/10^15 := by
  have he : |linear (rightV p) v k - rightT p v k| ≤ 5/(grid:ℝ) := by
    rw [linear_right]
    fin_cases k
    · change |floorS p * channel p v 2 - sin0 p * channel p v 2| ≤ _
      rw [← sub_mul,abs_mul]
      exact (mul_le_mul (trig hp).2 (channel_le hp hv 2) (abs_nonneg _)
        (one_div_nonneg.mpr gpos.le)).trans (by norm_num [grid])
    · change |-(cos0 p * channel p v 2) - -(cos0 p * channel p v 2)| ≤ _
      rw [sub_self,abs_zero]; norm_num [grid]
    · change |channel p v 3 - channel p v 3| ≤ _
      rw [sub_self,abs_zero]; norm_num [grid]
  have h := tangent_diff hp hp.2.2.2 hv k
  exact (abs_sub_le _ _ _).trans ((add_le_add h he).trans (by norm_num [grid]))

end
end Thomson.DelaunayHandoff.ShellPhysical.Native
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.right_motion
