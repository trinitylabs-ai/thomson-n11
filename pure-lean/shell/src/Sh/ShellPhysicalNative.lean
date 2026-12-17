import ShellPhysicalNativeRaw

/-! Relate all 55 physical chart dots to the archived dyadic 4 by 19
pair maps at a common radius and a common direction. The data used for
a pair are explicit and the rotation is only used to prove the error. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Native
open Frame33 Frame33.Native Transfer
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem rotate_exp (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A)
    (a x : Fin 3 → ℝ) :
    lin A (expRow a x) = expRow (lin A a) (lin A x) := by
  have hs : speed (lin A x) = speed x := by rw [speed,speed,sqNorm_lin A hA]
  funext k
  rw [expRow,hs]
  simp only [lin,expRow,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun t _ => by ring

theorem exp_unit {a x : Fin 3 → ℝ} (ha : ∑ k, a k ^ 2 = 1) (hx : dot a x = 0) :
    ∑ k, expRow a x k ^ 2 = 1 := by
  have ht (k) : expRow a x k ^ 2 = Real.cos (speed x) ^ 2 * a k ^ 2 +
      Real.sinc (speed x) ^ 2 * x k ^ 2 +
      (2 * Real.cos (speed x) * Real.sinc (speed x)) * (a k * x k) := by
    unfold expRow
    ring
  have hs : ∑ k, x k ^ 2 = speed x ^ 2 := (Real.sq_sqrt (by positivity)).symm
  unfold dot at hx
  simp only [ht,Finset.sum_add_distrib,← Finset.mul_sum,ha,hx,hs,mul_zero,add_zero,mul_one]
  rw [mul_comm (Real.sinc _ ^ 2),← mul_pow,angle_sinc,add_comm,Real.sin_sq_add_cos_sq]

theorem leftX_unit (p : Packet) (v : Fin 19 → ℝ) (r : ℝ) :
    ∑ k, leftX p v r k ^ 2 = 1 := by
  apply exp_unit left_unit
  rw [dot,Fin.sum_univ_three]
  change 1*(r*0) + 0*(r*channel p v 0) + 0*(r*channel p v 1) = 0
  ring

theorem rightX_unit {p : Packet} (hp : good p) (v : Fin 19 → ℝ) (r : ℝ) :
    ∑ k, rightX p v r k ^ 2 = 1 := by
  apply exp_unit (right_unit hp)
  rw [dot,Fin.sum_univ_three]
  change cos0 p*(r*(sin0 p*channel p v 2)) +
    sin0 p*(r*(-(cos0 p*channel p v 2))) + 0*(r*channel p v 3) = 0
  ring

theorem shot {p : Packet} (hp : good p) {v : Fin 19 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hh : r ≤ 1) (i : Fin 11) (b t : Fin 3 → ℝ) (hb : ∑ k, b k ^ 2 = 1)
    (center : ∀ k, |lin (mat p) (N11Shell.P i) k - b k| ≤ 4/10^15)
    (motion : ∀ k, |lin (mat p) (N11Shell.tang v i) k - t k| ≤ 201/10^15) :
    chord (lin (mat p) (N11Shell.shellChart r v i))
        (expRow b (fun k => r * t k)) ≤ 2 / 10^12 := by
  have he (k) : lin (mat p) (fun l => r*N11Shell.tang v i l) k =
      r * lin (mat p) (N11Shell.tang v i) k := by
    simp only [lin,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← archive_exp v hr i,Link.chart_center,rotate_exp _ (orth hp)]
  apply (exp_chord _ _ _ _ hb).trans
  have hc := chord_le (by norm_num) center
  have hs : ∀ k, |lin (mat p) (fun l => r*N11Shell.tang v i l) k - (fun k => r*t k) k| ≤
      201/10^15 := by
    intro k
    rw [he,← mul_sub,abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (motion k)
  have hm := chord_le (by norm_num) hs
  linarith only [hc,hm]

theorem dot_stable (a b c : Fin 3 → ℝ) (hc : ∑ k, c k ^ 2 = 1) :
    |dot a c - dot b c| ≤ chord a b := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have he : dot a c - dot b c = ∑ k, (a k-b k)*c k := by
    simp [dot,sub_mul,Finset.sum_sub_distrib]
  rw [sq_abs,he,Real.sq_sqrt (sqDistance_nonneg _ _)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => a k-b k) c
  rw [hc,mul_one] at hs
  exact hs

theorem model_of_good {p : Packet} (hp : good p) {v : Fin 19 → ℝ}
    (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1) :
    |dot (N11Shell.shellChart r v p.i) (N11Shell.shellChart r v p.j) -
      modelDot p v r| ≤ 4 / 10^12 := by
  have h1 := shot hp hr hh p.i leftP (leftT p v) left_unit (left_center hp) (left_motion hp hv)
  have h2 := shot hp hr hh p.j (rightP p) (rightT p v) (right_unit hp) (right_center hp)
    (right_motion hp hv)
  have h3 : ∑ k, lin (mat p) (N11Shell.shellChart r v p.j) k ^ 2 = 1 :=
    (sqNorm_lin _ (orth hp) _).trans (N11Shell.shellChart_unit r v p.j)
  have ha := (dot_stable _ (leftX p v r) _ h3).trans h1
  have hb := (dot_stable _ (rightX p v r) _ (leftX_unit p v r)).trans h2
  rw [dot_comm _ (leftX p v r),dot_comm (rightX p v r)] at hb
  have he : dot (lin (mat p) (N11Shell.shellChart r v p.i))
      (lin (mat p) (N11Shell.shellChart r v p.j)) =
      dot (N11Shell.shellChart r v p.i) (N11Shell.shellChart r v p.j) :=
    N11Shell.dot_lin _ (orth hp) _ _
  rw [he] at ha
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans (by norm_num))

theorem model_bound (n : Fin 55) {v : Fin 19 → ℝ} (hv : lengthSq v = 1)
    {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1) :
    |dot (N11Shell.shellChart r v (row n).i) (N11Shell.shellChart r v (row n).j) -
      modelDot (row n) v r| ≤ 4 / 10^12 :=
  model_of_good (all_good n) hv hr hh

theorem all_pairs (i j : Fin 11) (h : i < j) :
    ∃ n : Fin 55, (row n).i = i ∧ (row n).j = j ∧
      ∀ v, lengthSq v = 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        |dot (N11Shell.shellChart r v i) (N11Shell.shellChart r v j) -
          modelDot (row n) v r| ≤ 4 / 10^12 := by
  obtain ⟨n,rfl,rfl⟩ := complete i j h
  exact ⟨n,rfl,rfl,fun _ hv _ hr hh => model_bound n hv hr hh⟩

theorem model_cap (n : Fin 55) {v : Fin 19 → ℝ} (hv : lengthSq v = 1)
    {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1)
    (hc : dot (N11Shell.shellChart r v (row n).i) (N11Shell.shellChart r v (row n).j)
      ≤ 5668513/10000000) : modelDot (row n) v r ≤ 566898/1000000 := by
  linarith only [hc,(abs_le.mp (model_bound n hv hr hh)).1]

end
end Thomson.DelaunayHandoff.ShellPhysical.Native
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.all_pairs
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.model_cap
