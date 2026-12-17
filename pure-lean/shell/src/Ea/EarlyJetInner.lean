import EarlyJetFour
import EarlyJetBound

/-! Inner chart through 0.035. The right side admitting explicit
arithmetic verification below degree 5 is polynomial in u and r. -/
namespace Thomson.EarlyJet.Four
open N11Shell EarlyPair
open Thomson.DelaunayHandoff.ShellPhysical.Literal (no_collision)
noncomputable section
set_option maxHeartbeats 900000

def actual (u : Direction) (i j : Site) : Raw :=
  ⟨dot (P i) (P j), dot (tang u i) (P j), dot (P i) (tang u j),
    dot (tang u i) (tang u j), ∑ k, tang u i k ^ 2, ∑ k, tang u j k ^ 2⟩

theorem flow_eq (u : Direction) (i j : Site) :
    native u i j = (actual u i j).flow := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Raw.flow, ← ih]
    rfl

def polynomial (u : Direction) (r : ℝ) :=
  edges Finset.univ (fun i j => (actual u i j).total (cost i j) r)

theorem order5 {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : r ≤ 69/100) :
    polynomial u r - 109 * r^5 ≤ energy (shellChart r u) := by
  let g : Site → Site → ℝ := fun i j =>
    pairCubic (s1 i j) (s2 i j) (dot (shellChart r u i) (shellChart r u j))
  have h : edges Finset.univ g ≤ energy (shellChart r u) :=
    for_energy _ (shellChart_unit r u) (no_collision hu hr he)
  refine le_trans (Fifth.accumulate _ g (al u) r (rate_squared hu) hr ?_) h
  intro i j hij
  have hp := add_nonneg (al_nonneg u i) (al_nonneg u j)
  have hfee := Fifth.body hr hp (prices hij 5)
  refine (sub_le_sub_left hfee _).trans ?_
  dsimp only [g]
  rw [← contact_ev, ← Raw.eval_flow, ← flow_eq]
  exact (cost i j).lower (native_approx u i j hr) (native_majorant u i j) hr (by decide)

end
end Thomson.EarlyJet.Four

#print axioms Thomson.EarlyJet.Four.order5
