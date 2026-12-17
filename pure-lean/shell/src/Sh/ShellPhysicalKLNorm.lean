import ShellPhysicalKLPhysical
import ShellPhysicalKLTable

/-! Operator bound in the archive chart and the resulting uniform
positivity needed by all 55 least-squares projections. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem row_error (v : Fin 19 → ℝ) (i : Fin 11) (k : Fin 3) :
    (Archive.tangent v i k - N11Shell.tang v i k)^2 ≤ 2 / 10^26 * lengthSq v := by
  let f (j : Fin 19) := Archive.V i k j - Link.T (i,k) j
  have h : (∑ j, f j ^ 2) ≤ 2 / 10^26 := by
    calc
      _ ≤ ∑ _j : Fin 19, (3/10^14:ℝ)^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Archive.column_change _ _ _) 2
      _ ≤ _ := by norm_num
  have he : Archive.tangent v i k - N11Shell.tang v i k = ∑ j, f j*v j := by
    simp only [f,Archive.tangent,← Link.tang_eq,Frame.push,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f v).trans
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem row_le (v : Fin 19 → ℝ) (i : Fin 11) (k : Fin 3) :
    Archive.tangent v i k ^ 2 ≤
      (1 + 1 / 10^12)* N11Shell.tang v i k ^ 2 + (21 / 10^15)*lengthSq v := by
  have hz : 0 ≤ lengthSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hz,row_error v i k,
    sq_nonneg ((1 + 1/10^12)*N11Shell.tang v i k - Archive.tangent v i k)]

theorem archive_op (v : Fin 19 → ℝ) :
    (∑ i, ∑ k, Archive.tangent v i k ^ 2) ≤ (1 + 2/10^12)*lengthSq v := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun k _ => row_le v i k))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hz : 0 ≤ lengthSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := Link.frame_bound v
  change _ ≤ _ * lengthSq v at he
  linarith only [hz,h,he]

theorem projection_sq {p : Entry} (hp : KL.valid p) (v : Fin 19 → ℝ) :
    (∑ a, project p v a ^ 2) =
      (∑ k, Archive.tangent v p.i k ^ 2) + (∑ k, Archive.tangent v p.j k ^ 2) := by
  rw [left_sq hp,right_sq hp,Fin.sum_univ_four]
  ring

theorem projection_op {p : Entry} (hp : KL.valid p) (v : Fin 19 → ℝ) :
    (∑ a, project p v a ^ 2) ≤ (1 + 2/10^12)*lengthSq v := by
  rw [projection_sq hp]
  apply le_trans _ (archive_op v)
  have hij : p.i < p.j := hp.1
  have he : ({p.i,p.j} : Finset (Fin 11)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ∑ k, Archive.tangent v i k ^ 2)
    he (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simpa [hij.ne] using h

theorem lambda_pos : 0 < lambda := by norm_num [lambda]

theorem shifted_PSD {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ) :
    lambda * (∑ a, y a ^ 2) ≤ price p y := by
  have h := projection_op hp (complete p y)
  have hh : 0 ≤ price p y := by
    rw [← norm_complete hp]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [project_complete hp,lengthSq,norm_complete hp] at h
  unfold lambda
  linarith only [h,hh]

theorem local_grid_slack {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ}
    (hv : lengthSq v ≤ 1) :
    (∑ a, project p v a ^ 2) ≤ lengthSq v + 20/G := by
  unfold G
  norm_num
  linarith only [hv,projection_op hp v]

theorem length_split {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ}
    {y : Fin 4 → ℝ} (he : project p v = y) :
    price p y + lambda * (∑ i, ∑ k,
      (Archive.tangent v i k - ∑ a, lift p i k a*y a)^2) ≤ lengthSq v := by
  let u := fun j => v j-complete p y j
  have h : ∀ i k, Archive.tangent v i k - ∑ a, lift p i k a*y a = Archive.tangent u i k := by
    intro i k
    rw [← lift_complete hp]
    simp only [Archive.tangent,u,mul_sub,Finset.sum_sub_distrib]
  simp_rw [h]
  have hz : 0 ≤ lengthSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : lengthSq v = price p y + lengthSq u := cost_decomposition hp he
  unfold lambda
  linarith only [heq,hz,archive_op u]

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.shifted_PSD
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.length_split
