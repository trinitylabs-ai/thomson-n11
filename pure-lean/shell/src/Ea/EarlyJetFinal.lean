import EarlyJetRound
/-! Actual root shell low annulus. The inner 0.035 bound requires no external
CapChain prices. Center separation and the short displacement imply the
weak 119/200 cap used in the stationary second-order transfer. -/
namespace Thomson.EarlyJet.Packed
open Finset Packet Four
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem budget123 {u : Dir} (hu : (∑ i, u i ^ 2) = 1) :
    -(22/10^8) ≤ T1 u ∧ W u - 1/10^12 ≤ T2 u ∧ -(19*W u+1/10^12) ≤ T3 u := by
  have h₁ := total_bound (fun e => eq01 (Packet.deriv u e.i e.j) (actual u e.i e.j))
    (fun e => eq01 (short e) (rounded u e)) (d:=1/10^14)
    (fun e he => (physical_gap hu e he).1)
  have h₂ := total_bound (fun e => eq02 (Packet.deriv u e.i e.j) (actual u e.i e.j))
    (fun e => eq02 (short e) (rounded u e)) (d:=1/10^14)
    (fun e he => (physical_gap hu e he).2.1)
  have h₃ := total_bound (fun e => eq03 (Packet.deriv u e.i e.j) (actual u e.i e.j))
    (fun e => eq03 (short e) (rounded u e)) (d:=1/10^14)
    (fun e he => (physical_gap hu e he).2.2)
  rw [collect1] at h₁
  rw [collect2] at h₂
  rw [collect3] at h₃
  refine ⟨?_,?_,?_⟩
  · rw [T1,edges_data]
    refine le_trans ?_ h₁
    linarith only [estimate1 reg hu]
  · rw [T2,edges_data]
    refine le_trans ?_ h₂
    linarith only [estimate2 reg u]
  · rw [T3,edges_data]
    refine le_trans ?_ h₃
    linarith only [estimate3 reg planes hu]

theorem chart {u : Dir} (hu : (∑ i, u i ^ 2) = 1) {r : ℝ}
    (hl : 1/10000 ≤ r) (hh : r ≤ 7/200) :
    comparisonU + 1/1000*r^2 ≤ energy (N11Shell.shellChart r u) := by
  obtain ⟨h₁,h₂,h₃⟩ := budget123 hu
  refine le_trans ?_ (order5 hu (by linarith) (by linarith))
  rw [assembled]
  exact margin hl hh (min_W hu) (budget0 u) h₁ h₂ h₃ (budget4 hu)

theorem price : Literal.ShellPrice (1/10000) (7/200) := by
  intro r u hl hh hc _ _
  exact le_trans (by linarith only [pow_le_pow_left₀ (by norm_num) hl 2]) (chart hc.unit hl hh)

open BridgeMove N11ArchiveKernel
theorem short_transfer {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (hp : Competitive p) (hr : r ≤ 7/200) :
    energy h.shadow ≤ energy p + 16/10^21 := by
  have hm : 2*move N11Shell.P h.shadow ≤ (1/20)^2 := by
    have hh : move N11Shell.P h.shadow ≤ (1 + 74/10^15)*r^2 :=
      Literal.chart_move (v:=h.unitDirection) h.unitDirection_unit r
    linarith only [hh,pow_le_pow_left₀ h.pos.le hr 2]
  have hx : Cap h.shadow (522/1000 + 1/20) := cap_move N11Shell.P_unit h.shadow_unit
    Literal.center_bound (by norm_num) hm
  have hu := h.undo_unit h.shadow_unit
  have hy : Cap (h.undo h.shadow) (522/1000 + 1/20) := by
    intro i j hij
    simp only [Registered.undo,rotate,Function.comp_apply,Thomson.dot,
      N11Shell.dot_lin _ (rows_to_cols _ h.orth)]
    exact hx _ _ (h.σ.symm.injective.ne hij)
  have hs : 2*move (h.undo h.shadow) p ≤ (1/100)^2 := by
    have tt : move (h.undo h.shadow) p = move p (h.undo h.shadow) :=
      sum_congr rfl fun i _ => sqDistance_comm _ _
    rw [tt]
    linarith only [h.shadow_move]
  have hc := cap_move hu hp.1 hy (by norm_num) hs
  have hv := stationary_transfer hp.1 hu hp.2.2.1
    (cap_mono hc (by norm_num)) (cap_mono hy (by norm_num))
  rw [h.undo_energy] at hv
  linarith only [hv,h.shadow_move]

theorem band : RootCover.Band (1/10000) (7/200) := by
  intro p hp hl hh
  obtain ⟨r,hr,hb,⟨h⟩⟩ := registration_interval hp.1 (by norm_num) (by norm_num)
    hl hh (by norm_num)
  have hprice : comparisonU + 1/1000*r^2 ≤ energy h.shadow :=
    chart h.unitDirection_unit hr hb
  linarith only [hprice,short_transfer h hp hb,pow_le_pow_left₀ (by norm_num) hr 2]

end
end Thomson.EarlyJet.Packed
#print axioms Thomson.EarlyJet.Packed.chart
#print axioms Thomson.EarlyJet.Packed.price
#print axioms Thomson.EarlyJet.Packed.band
