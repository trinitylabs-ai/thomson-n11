import BatchShellPhysical
import ShellPhysicalSeparationInt

/-! Collision freedom for all rational-chart directions through 0.69, and
the stronger cap transfer for any direction that arises by registration. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel BridgeMove
noncomputable section
set_option maxHeartbeats 1800000

namespace Literal
open Frame33 Frame33.PoseData

theorem center_bound : Cap N11Shell.P (522/1000) := by
  intro i j hij
  have hp := valid_all 0
  unfold dot
  simp only [← center_row _ hp, div_mul_div_comm, ← Finset.sum_div]
  rw [div_le_div_iff₀ (mul_pos (mpos _ hp i) (mpos _ hp j)) (by norm_num)]
  have he := (Int.cast_le (R := ℝ)).mpr (center_cap i j hij)
  simpa only [Int.cast_mul,Int.cast_ofNat,Link.sum_cast] using he

theorem row_movement (v : Fin 19 → ℝ) (a : ℝ) (i : Fin 11) :
    sqDistance (N11Shell.P i) (N11Shell.shellChart a v i) ≤ (N11Shell.al v i * a)^2 := by
  apply sqDistance_le_angle_sq _ _ (N11Shell.P_unit i) (N11Shell.shellChart_unit a v i)
  have hc : dot (N11Shell.P i) (N11Shell.P i) = 1 := by
    simpa only [dot,pow_two] using N11Shell.P_unit i
  have ht := N11Shell.ehat_perp v i
  simp only [dot] at hc ht
  simp only [N11Shell.shellChart,PairDot.rot,mul_add,← mul_assoc,Finset.sum_add_distrib,
    ← Finset.sum_mul,hc,ht,one_mul,zero_mul,add_zero]

theorem chart_move {v : Fin 19 → ℝ} (hv : lengthSq v = 1) (a : ℝ) :
    move N11Shell.P (N11Shell.shellChart a v) ≤ (1+74/10^15) * a^2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row_movement v a i)).trans ?_
  have hsq (i : Fin 11) : N11Shell.al v i ^ 2 = ∑ k, N11Shell.tang v i k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [mul_pow,← Finset.sum_mul,hsq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
  have h := Link.frame_bound v
  unfold lengthSq at hv
  rwa [hv,mul_one] at h

theorem no_collision {v : Fin 19 → ℝ} {a : ℝ} (hv : (∑ j, v j ^ 2) = 1)
    (ha : 0 ≤ a) (he : a ≤ 69/100) :
    NoCollisions (N11Shell.shellChart a v) := by
  intro i j hij heq
  let q := N11Shell.shellChart a v
  have htwo : D N11Shell.P q i + D N11Shell.P q j ≤ move N11Shell.P q := by
    have e : ({i,j} : Finset S) ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=D N11Shell.P q) e
      (fun k _ _ => sqDistance_nonneg _ _)
    simpa [hij,move] using h
  have hdist : sqDistance (N11Shell.P i) (N11Shell.P j) ≤
      2 * (D N11Shell.P q i + D N11Shell.P q j) := by
    change q i = q j at heq
    unfold D sqDistance
    rw [heq,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      linarith only [sq_nonneg (N11Shell.P i k + N11Shell.P j k - 2*q j k)]
  rw [sqDistance_eq_two_sub_dot (N11Shell.P_unit i) (N11Shell.P_unit j)] at hdist
  have hu : move N11Shell.P q ≤ (1+74/10^15)*a^2 := chart_move (v:=v) hv a
  linarith only [htwo,hdist,hu,center_bound i j hij,pow_le_pow_left₀ ha he 2]

theorem no_collision_under_cap {p : Configuration 11} {u : ℝ} (hp : OnUnitSphere p)
    (hc : Cap p u) (hu : u < 1) : NoCollisions p := by
  intro i j hij hx
  have he := hc i j hij
  have ht : dot (p j) (p j) = 1 := by simpa only [dot,pow_two] using hp j
  rw [hx,ht] at he
  exact (not_le.mpr hu) he
end Literal

theorem Registered.full_chart {p : Configuration 11} {r : ℝ}
    (h : Registered p r) (hp : Competitive p) (hc : CapChain.PhysicalPrices comparisonU) :
    let v := h.unitDirection
    Literal.Cone r v ∧
    OnUnitSphere (N11Shell.shellChart r v) ∧
    NoCollisions (N11Shell.shellChart r v) ∧
    Cap (N11Shell.shellChart r v) (5667263/10000000 + 2/10^11) ∧
    energy (N11Shell.shellChart r v) ≤ energy p + 16/10^21 := by
  have hcap := h.shadow_cap_general (cap_of_prices hc hp)
  exact ⟨Literal.cone h,h.shadow_unit,
    Literal.no_collision_under_cap h.shadow_unit hcap (by norm_num), hcap,
    h.shadow_price_quadratic hp hc⟩
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Literal.no_collision
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.full_chart
