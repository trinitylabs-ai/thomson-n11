import ShellPhysicalNative

/-! Single scalar price for transferring all 55 native pair inequalities
to the literal chart, and the common bound on the four input velocities. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Native
open Frame33 Frame33.Native Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem motion_l2 {a b : Fin 3 → ℝ} (h : ∀ k, |a k - b k| ≤ 201/10^15) :
    (∑ k, b k ^ 2) ≤ (1 + 1/10^12) * (∑ k, a k ^ 2) + 3*(5/10^14) := by
  have he (k : Fin 3) :
      b k ^ 2 ≤ (1 + 1/10^12) * a k ^ 2 + 5/10^14 := by
    have ht : (a k - b k)^2 ≤ (201/10^15 : ℝ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    linarith only [ht,sq_nonneg ((1+1/10^12)*a k - b k)]
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      Finset.sum_le_sum (s:=Finset.univ) (fun k _ => he k)

theorem pair_velocities {v : Fin 19 → ℝ} (hv : lengthSq v = 1)
    {i j : Fin 11} (hij : i ≠ j) :
    (∑ k, N11Shell.tang v i k ^ 2) + (∑ k, N11Shell.tang v j k ^ 2) ≤ 1 + 74/10^15 := by
  have ht := Link.frame_bound v
  unfold lengthSq at hv
  rw [hv,mul_one] at ht
  refine le_trans ?_ ht
  have he : ({i,j} : Finset (Fin 11)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ∑ k, N11Shell.tang v i k ^ 2)
    he (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simpa [hij] using h

theorem speed_sq {p : Packet} (hp : good p) {v : Fin 19 → ℝ} (hv : lengthSq v = 1) :
    (∑ a, channel p v a ^ 2) ≤ 1 + 1/10^11 := by
  have h1 := motion_l2 (left_motion hp hv)
  have h2 := motion_l2 (right_motion hp hv)
  rw [sqNorm_lin _ (orth hp)] at h1 h2
  have hs : (∑ k, leftT p v k ^ 2) + (∑ k, rightT p v k ^ 2) =
      ∑ a, channel p v a ^ 2 := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_four]
    change 0^2 + channel p v 0 ^ 2 + channel p v 1 ^ 2 +
      ((sin0 p * channel p v 2) ^ 2 + (-(cos0 p * channel p v 2)) ^ 2 +
        channel p v 3 ^ 2) = _
    linarith only [congrArg (fun c => c * channel p v 2 ^ 2) (trig hp).1]
  have hij : p.i < p.j := hp.1
  linarith only [h1,h2,hs,pair_velocities hv hij.ne]

def cost (s : ℝ) := 1 / Real.sqrt (2 - 2 * s)
def totalCost (v : Fin 19 → ℝ) (r : ℝ) :=
  ∑ n, cost (modelDot (row n) v r)

theorem cost_le {s t : ℝ} (hs : s ≤ 566898/1000000)
    (ht : t ≤ 566898/1000000) (h : t - s ≤ 4/10^12) :
    cost t ≤ cost s + 6/10^12 := by
  let a := Real.sqrt (2-2*s)
  let b := Real.sqrt (2-2*t)
  have ha : 93/100 ≤ a := Real.le_sqrt_of_sq_le (by linarith only [hs])
  have hb : 93/100 ≤ b := Real.le_sqrt_of_sq_le (by linarith only [ht])
  have pa : 0 < a := by linarith only [ha]
  have pb : 0 < b := by linarith only [hb]
  have hsq : a^2 - b^2 ≤ 8/10^12 := by
    rw [show a^2 = 2-2*s from Real.sq_sqrt (by linarith only [hs]),
        show b^2 = 2-2*t from Real.sq_sqrt (by linarith only [ht])]
    linarith only [h]
  have hab : a - b ≤ 44/10^13 := by
    rcases le_total a b with le|le
    · linarith only [le]
    have h1 := mul_nonneg (show 0 ≤ a+b-186/100 by linarith only [ha,hb])
      (sub_nonneg.mpr le)
    linarith only [hsq,h1]
  have hl := mul_le_mul ha hb (by norm_num) pa.le
  change 1/b ≤ 1/a + 6/10^12
  field_simp
  linarith only [hl,hab]

def edge (n : Fin 55) := ((row n).i,(row n).j)
def edges := (Finset.univ : Finset (Fin 11 × Fin 11)).filter fun e => e.1 < e.2

theorem edge_image : Finset.univ.image edge = edges := by
  ext ⟨i,j⟩
  simp only [Finset.mem_image,Finset.mem_univ, true_and,edges,Finset.mem_filter,edge,Prod.mk.injEq]
  exact ⟨by rintro ⟨n,rfl,rfl⟩; exact (all_good n).1,complete i j⟩

theorem edge_sum (p : Configuration 11) :
    (∑ n, 1 / Real.sqrt (sqDistance (p (row n).i) (p (row n).j))) = energy p := by
  have hinj : Set.InjOn edge (Finset.univ : Finset (Fin 55)) := by
    apply Finset.card_image_iff.mp
    rw [edge_image,Finset.card_univ,Fintype.card_fin]
    decide +kernel
  let f := fun e : Fin 11 × Fin 11 => 1 / Real.sqrt (sqDistance (p e.1) (p e.2))
  change (∑ n, f (edge n)) = _
  rw [← Finset.sum_image hinj,edge_image,edges,Finset.sum_filter,Fintype.sum_prod_type]
  rfl

theorem total_price {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    totalCost v r ≤ energy (N11Shell.shellChart r v) + 33 / 10^11 := by
  let p := N11Shell.shellChart r v
  have hu : OnUnitSphere p := N11Shell.shellChart_unit _ _
  have h (n : Fin 55) : cost (modelDot (row n) v r) ≤
      1 / Real.sqrt (sqDistance (p (row n).i) (p (row n).j)) + 6/10^12 := by
    have he := hc _ _ (show (row n).i < (row n).j from (all_good n).1).ne
    rw [sqDistance_eq_two_sub_dot (hu _) (hu _)]
    refine cost_le (he.trans (by norm_num)) (model_cap n hv hr hh he) ?_
    exact (le_abs_self _).trans (by rw [abs_sub_comm];exact model_bound n hv hr hh)
  have ho := Finset.sum_le_sum (s:=Finset.univ) (fun n _ => h n)
  rw [Finset.sum_add_distrib,edge_sum p] at ho
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ho
  change (∑ n, cost (modelDot (row n) v r)) ≤ energy p + _
  linarith only [ho]

end
end Thomson.DelaunayHandoff.ShellPhysical.Native
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.speed_sq
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Native.total_price
