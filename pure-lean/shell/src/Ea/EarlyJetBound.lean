import EarlyJetPhysical
import EarlyJetScalar

/-! Combined chart Taylor bound. Only two higher-order terms remain for
cutoff 9. Later cutoffs can be substituted using the SAME energy theorem.
The residual polynomial comparison to the Gram forms remains separate. -/
namespace Thomson.EarlyJet
open EarlyPair N11Shell
open Thomson.DelaunayHandoff.ShellPhysical.Link (frame_bound)
open Thomson.DelaunayHandoff.ShellPhysical.Literal (no_collision)
noncomputable section
set_option maxHeartbeats 800000

def retained (u : Direction) (r : ℝ) (n : ℕ) (i j : Site) :=
  tval (jet u i j) r 7 - tax (jet u i j) r 7 n
def base (u : Direction) (r : ℝ) (n : ℕ) := edges Finset.univ (retained u r n)

theorem rate_squared {u : Direction} (hu : (∑ k, u k ^ 2) = 1) :
    (∑ i, al u i ^ 2) ≤ frameHi := by
  have f := frame_bound u
  rw [hu, mul_one] at f
  have hs (i : Site) : (al u i)^2 = ∑ k, tang u i k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [hs]
  exact f

theorem chart_bound {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : r ≤ hi) {n : ℕ} (hn : 8 ≤ n) :
    base u r n - fee n * r^2 ≤ energy (shellChart r u) := by
  have he' : r ≤ 69/100 := he.trans (by norm_num [hi])
  let g : Site → Site → ℝ := fun i j =>
    pairCubic (s1 i j) (s2 i j) (dot (shellChart r u i) (shellChart r u j))
  have h : edges Finset.univ g ≤ energy (shellChart r u) :=
    for_energy _ (shellChart_unit r u) (no_collision hu hr he')
  refine le_trans (accumulate _ g (al u) (rate_squared hu) r n ?_) h
  intro i j hij
  have hp := add_nonneg (al_nonneg u i) (al_nonneg u j)
  have hfee := term_price hn hp (rate hu hij) hr he (prices hij n)
  refine (sub_le_sub_left hfee _).trans ?_
  dsimp only [g]
  rw [← contact_ev]
  exact lower_bound (cost i j) (native_approx u i j hr) (native_majorant u i j)
    hr hp le_rfl (by omega) (by omega)

theorem order9 {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : r ≤ hi) :
    base u r 9 - 94 / 10^6 * r^2 ≤ energy (shellChart r u) :=
  le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right cost9 (sq_nonneg _)) _)
    (chart_bound hu hr he (by decide))

theorem order11 {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : r ≤ hi) :
    base u r 11 - 735 / 10^9 * r^2 ≤ energy (shellChart r u) :=
  le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right cost11 (sq_nonneg _)) _)
    (chart_bound hu hr he (by decide))

theorem order15 {u : Direction} (hu : (∑ k, u k ^ 2) = 1)
    {r : ℝ} (hr : 0 ≤ r) (he : r ≤ hi) :
    base u r 15 - 169 / 10^13 * r^2 ≤ energy (shellChart r u) :=
  le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right cost15 (sq_nonneg _)) _)
    (chart_bound hu hr he (by decide))

end
end Thomson.EarlyJet

#print axioms Thomson.EarlyJet.order9
#print axioms Thomson.EarlyJet.order11
#print axioms Thomson.EarlyJet.order15
