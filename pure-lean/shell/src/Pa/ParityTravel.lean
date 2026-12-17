import BatchShellPhysical
import ShellPhysicalNativePrice
/-! Non-identity physical comparison at a *common* radius.
No exact symmetry of the stored coordinate vectors is assumed. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Parity
open N11ArchiveKernel BridgeMove Transfer
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6700
abbrev Dir := Fin 19 → ℝ
abbrev Site := Fin 11
abbrev Axis := Fin 3
structure Action where
  perm : Equiv.Perm Site
  M : Axis → Axis → ℝ
  orth : ColumnsOrthonormal M

namespace Action
variable (a : Action)
def undo (x : Configuration 11) : Configuration 11 :=
  rotate (fun i j => a.M j i) (x ∘ a.perm.symm)

theorem unit {x : Configuration 11} (hx : OnUnitSphere x) : OnUnitSphere (a.undo x) :=
  onUnitSphere_rotate _ (rows_to_cols _ a.orth) _ (fun i => hx (a.perm.symm i))

theorem hit (x : Configuration 11) (i : Site) :
    lin a.M (a.undo x (a.perm i)) = x i := by
  simp only [undo,rotate,Function.comp_apply,Equiv.symm_apply_apply,Metric.inverse_frame a.orth]

theorem cost (x : Configuration 11) : energy (a.undo x) = energy x := by
  rw [undo,energy_rotate _ (rows_to_cols _ a.orth),energy_reindex]

theorem dist (x y : Configuration 11) (i : Site) :
    chord (x (a.perm i)) (a.undo y (a.perm i)) = chord (lin a.M (x (a.perm i))) (y i) := by
  rw [chord,chord,← sqDistance_lin _ a.orth, hit]

def Near (r : ℝ) (d v : Dir) : Prop :=
  (∀ i k, |lin a.M (Link.C (a.perm i)) k - Link.C i k| ≤ 1/10^6) ∧
  ∀ i k, |lin a.M (fun j => r*N11Shell.tang d (a.perm i) j) k -
        r*N11Shell.tang v i k| ≤ 1/10^6

theorem compare {r : ℝ} {d v : Dir} (hr : 0 ≤ r) (hn : a.Near r d v) (i : Site) :
    chord (N11Shell.shellChart r d (a.perm i))
      (a.undo (N11Shell.shellChart r v) (a.perm i)) ≤ 16 / 10^6 := by
  rw [a.dist,← archive_exp d hr,← archive_exp v hr,Native.rotate_exp _ a.orth]
  have hb (k : Axis) : |Link.C i k| ≤ 1 := by
    simpa only [Link.radial,if_true] using Link.radial_le (i,k) i
  refine (chord_le (by norm_num : (0:ℝ) ≤ 8/10^6) ?_).trans (by norm_num)
  intro k
  exact (exp_error (by norm_num : (0:ℝ) ≤ 1/10^6) hb (hn.1 i) (hn.2 i) k).trans (by norm_num)

theorem move_bound {p : Configuration 11} {r : ℝ} (h : Registered p r)
    {v : Dir} (hn : a.Near r h.unitDirection v) :
    move p (h.undo (a.undo (N11Shell.shellChart r v))) ≤ (3521/40000000 : ℝ)^2 := by
  rw [h.undo_move]
  let x := a.undo (N11Shell.shellChart r v)
  have hh (i : Site) : D h.q x i ≤ (17/10^6 : ℝ)^2 := by
    have h1 : chord (h.q i) (h.shadow i) ≤ 374/10^14 :=
      (h.shadow_error i).trans (by unfold debit; linarith only [h.upper])
    have h2 : chord (h.shadow i) (x i) ≤ 16/10^6 := by
      simpa only [Equiv.apply_symm_apply] using a.compare h.pos.le hn (a.perm.symm i)
    have h3 : chord (h.q i) (x i) ≤ 17/10^6 := (chord_triangle _ (h.shadow i) _).trans
      (by linarith only [h1,h2])
    exact (chord_sq _ _).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans (by norm_num [Site])

theorem cap_push (x : Configuration 11) {b : ℝ} (h : Cap (a.undo x) b) : Cap x b := by
  intro i j hij
  have hv := h (a.perm i) (a.perm j) (a.perm.injective.ne hij)
  rw [← a.hit x i, ← a.hit x j]
  simp only [dot,N11Shell.dot_lin _ a.orth]
  exact hv

theorem transported (prices : CapChain.PhysicalPrices comparisonU)
    {p : Configuration 11} {r : ℝ} (hp : Competitive p) (h : Registered p r)
    {v : Dir} (hn : a.Near r h.unitDirection v) :
    Cap (N11Shell.shellChart r v) (5668513/10000000) ∧
    energy (N11Shell.shellChart r v) ≤ comparisonU + 1/1000000 := by
  let x := a.undo (N11Shell.shellChart r v)
  obtain ⟨hc,he⟩ := bridge_chord hp
    (h.undo_unit (a.unit (N11Shell.shellChart_unit r v)))
    (cap_of_prices prices hp) (a.move_bound h hn)
  rw [h.undo_energy,a.cost] at he
  refine ⟨a.cap_push _ ?_,he⟩
  intro i j hij
  have h1 := hc (h.σ i) (h.σ j) (h.σ.injective.ne hij)
  have hi : lin h.B (h.undo x (h.σ i)) = x i := congrFun (h.undo_pose x) i
  have hj : lin h.B (h.undo x (h.σ j)) = x j := congrFun (h.undo_pose x) j
  change dot (x i) (x j) ≤ _
  rw [← hi,← hj]
  simp only [dot,N11Shell.dot_lin _ h.orth]
  exact h1
end Action
end
end Thomson.DelaunayHandoff.ShellPhysical.Parity
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Parity.Action.transported
