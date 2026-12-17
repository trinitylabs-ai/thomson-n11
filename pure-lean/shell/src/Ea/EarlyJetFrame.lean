import EarlyJetAlign
import EarlyJetInner
namespace Thomson.EarlyJet.Packet
open Finset
open Thomson.DelaunayHandoff.ShellPhysical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

theorem center (i : S) (k : V) :
    N11Shell.P i k = (pos i k:ℝ) / den i := by
  rw [← Link.chart_center]
  unfold Link.C
  rw [div_eq_div_iff (Link.positive' i k).ne' (den_pos i).ne']
  have h := congrArg (fun z : Int => (z:ℝ)) ((Packed.denom.1 i).2 k)
  simp only [Int.cast_mul] at h
  rw [← h,pos,Int.cast_mul]
  ring

theorem chart_t (i : S) (k : V) (j : C) :
    Link.T (i,k) j = (vel i j k:ℝ) / den i := by
  simp only [Link.T,Link.row]
  rw [div_eq_div_iff (Link.positive' i k).ne' (den_pos i).ne']
  have h := congrArg (fun z : Int => (z:ℝ)) ((Packed.denom.1 i).2 k)
  simp only [Int.cast_mul] at h
  rw [← h,vel,Int.cast_mul]
  ring

theorem tangent (u : Direction) (i : S) (k : V) :
    N11Shell.tang u i k = ∑ p, (vel i p k:ℝ)/den i * u p := by
  rw [← Link.tang_eq]
  unfold Frame.push
  exact sum_congr rfl fun p _ => by rw [chart_t]

theorem dot_chart (i j : S) (f g : V → ℤ) :
    (∑ k, (f k:ℝ)/den i * ((g k:ℝ)/den j)) = (dot f g:ℝ) / dd i j := by
  simp only [div_mul_div_comm,← Finset.sum_div]
  simp [dd,dot,Fin.sum_univ_succ,add_assoc]

theorem dot0 (u : Direction) (i j : S) :
    (Four.actual u i j).c = (cc i j:ℝ) / dd i j := by
  dsimp only [Four.actual,cc,Thomson.dot]
  simp only [center]
  exact dot_chart i j _ _

theorem dotL (u : Direction) (i j : S) :
    (Four.actual u i j).l = ∑ p, (ll i j p:ℝ) / dd i j * u p := by
  dsimp only [Four.actual,ll,Thomson.dot]
  simp only [tangent,center,← dot_chart,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring

theorem dotR (u : Direction) (i j : S) :
    (Four.actual u i j).w = ∑ p, (ww i j p:ℝ) / dd i j * u p := by
  dsimp only [Four.actual,ww,Thomson.dot]
  simp only [tangent,center,← dot_chart,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring

def deriv (u : Direction) (i j : S) :=
  Four.derivatives (cost i j) (Four.actual u i j).c

theorem physical (u : Direction) {i j : S} (hij : i < j) :
    (deriv u i j).v = (k0 i j:ℝ) / zz i j ∧ (deriv u i j).b1 = (k1 i j:ℝ) / zz i j ∧
      (deriv u i j).b2 = (k2 i j:ℝ) / zz i j ∧ (deriv u i j).b3 = (k3 i j:ℝ) / zz i j := by
  rw [deriv,dot0]
  exact align hij

end
end Thomson.EarlyJet.Packet
