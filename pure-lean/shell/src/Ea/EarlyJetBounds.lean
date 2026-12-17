import EarlyJetFrame
import EarlyJetBudget
import EarlyJetVerified

namespace Thomson.EarlyJet.Packed
open Finset Packet Four
open Thomson.DelaunayHandoff.ShellPhysical.Link (frame_bound)
open Thomson.DelaunayHandoff (comparisonU)
noncomputable section
set_option maxHeartbeats 1000000

def hess (u : Dir) (i : S) := ∑ k, N11Shell.tang u i k ^ 2
def T0 (u : Dir) := edges univ (fun i j => (deriv u i j).v)
def T1 (u : Dir) := edges univ (fun i j => Four.q1 (deriv u i j) (actual u i j).dot1)
def T2 (u : Dir) := edges univ (fun i j => Four.q2 (deriv u i j) (actual u i j).dot1 (actual u i j).dot2)
def T3 (u : Dir) := edges univ (fun i j => Four.q3 (deriv u i j) (actual u i j).dot1 (actual u i j).dot2 (actual u i j).dot3)
def T4 (u : Dir) := edges univ (fun i j => Four.q4 (deriv u i j) (actual u i j).dot1 (actual u i j).dot2 (actual u i j).dot3 (actual u i j).dot4)

theorem assembled (u : Dir) (r : ℝ) :
    polynomial u r = T0 u + T1 u * r + T2 u * r^2 + T3 u * r^3 + T4 u * r^4 := by
  simp only [polynomial,T0,T1,T2,T3,T4,edges,Raw.total,upto,Packet.deriv,
    sum_mul, ite_mul,zero_mul]
  all_goals
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp

theorem budget0 (u : Dir) : comparisonU ≤ T0 u :=
  edge0 (deriv u) fun _ _ hij => (physical u hij).1

theorem hess_nonneg (u : Dir) (i : S) : 0 ≤ hess u i := sum_nonneg fun _ _ => sq_nonneg _
theorem hess_sum {u : Dir} (hu : (∑ k, u k ^ 2) = 1) :
    (∑ i, hess u i) ≤ 1 + 74/10^15 := by
  have h := frame_bound u
  rw [hu,mul_one] at h
  exact h

theorem budget4 {u : Dir} (hu : (∑ k, u k ^ 2) = 1) : -(104*W u) ≤ T4 u := by
  refine edge4 reg hu (hess u) (hess_nonneg u) (hess_sum hu) _ ?_
  intro i j hij
  obtain ⟨_,h1,h2,h3⟩ := physical u hij
  refine quart (p:=actual u i j) reg hu hij h1 h2 h3 ?_ (dotL _ _ _) (dotR _ _ _)
    (hess_nonneg _ _) (hess_nonneg _ _) ?_ ?_
  · exact PairDot.abs_dot_le_one (N11Shell.P_unit i) (N11Shell.P_unit j)
  · simp only [actual,Thomson.dot]
    have hp := sum_nonneg (s:=univ) (fun k _ => sq_nonneg (N11Shell.tang u i k + N11Shell.tang u j k))
    have hn := sum_nonneg (s:=univ) (fun k _ => sq_nonneg (N11Shell.tang u i k - N11Shell.tang u j k))
    simp only [add_sq,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at hp hn
    rw [abs_le]
    constructor <;> linarith
  · have hh := sum_le_sum_of_subset_of_nonneg (f := hess u)
      (subset_univ ({i,j} : Finset S)) (fun _ _ _ => hess_nonneg _ _)
    rw [sum_pair (ne_of_lt hij)] at hh
    exact hh.trans (hess_sum hu)

end
end Thomson.EarlyJet.Packed
#print axioms Thomson.EarlyJet.Packed.budget4
