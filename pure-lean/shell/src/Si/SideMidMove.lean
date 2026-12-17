import SideMid37
namespace Thomson.Frame33.SideMid
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.BridgeMove
open KL Domain
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 19000

theorem shift (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x-y| ≤ 19/(Thomson.EarlyJet.Price74.B:ℝ)) :
    |x-y| ≤ 1/1000000000 ∧ |x^2-y^2| ≤ 2/1000000000 := by
  have hw : |x-y| ≤ 1/1000000000 := hd.trans (by norm_num [Thomson.EarlyJet.Price74.B])
  have hv : |x+y| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hx,hy])
  have ht := mul_le_mul hw hv (abs_nonneg _) (by norm_num)
  rw [← abs_mul, show (x-y)*(x+y) = x^2-y^2 by ring] at ht
  exact ⟨hw,ht.trans (by norm_num)⟩

theorem shift4 (u v : Fin 4 → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (hd : ∀ i, |u i - v i| ≤ 19/(Thomson.EarlyJet.Price74.B:ℝ))
    (h : 600 ≤ quad v) : 0 ≤ quad u := by
  have H (i) := shift _ _ (hu i) (hv i) (hd i)
  have dl (i) := (abs_le.mp (H i).1).1
  have du (i) := (abs_le.mp (H i).1).2
  have sl (i) := (abs_le.mp (H i).2).1
  unfold quad at h ⊢
  linarith only [h,du 0,dl 1,du 2,dl 3,sl 0,sl 1,sl 2,sl 3]

theorem native37 {v : Fin 19 → ℝ} (hv : lengthSq v = 1)
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 69/100)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    600 ≤ quad (project (pick 37) (fun i => r * v i)) := by
  have hp := valid_pick 37
  apply chartBound
  · have h := projection_op hp (fun i => r * v i)
    rw [radial_sq hv] at h
    exact h.trans (by linarith only [pow_le_pow_left₀ hr hu 2])
  · have neq : (pick 37).i ≠ (pick 37).j := fun he => (ne_of_lt hp.1) (congrArg Fin.val he)
    have h := Archive.cap_change hv hr (hu.trans (by norm_num)) hc _ _ neq
    rw [radial_pair hp] at h
    exact h

theorem usable37 {x : Dir} (hx : lengthSq x = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 69/100)
    (hc : Cap (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x))
      (5668513/10000000)) :
    0 ≤ quad (fun i => r*(all 37).y x i) := by
  have hp := valid_pick 37
  have hv := (Parity.normpush _ (Parity.orth Parity.normal) x).trans hx
  have hy := close_unit hp Parity.normal (audited 37).2.2 hx hr (hu.trans (by norm_num))
  exact shift4 _ _ hy.1 hy.2
    (maps_close hp Parity.normal (audited 37).2.2 (xs hx) hr (hu.trans (by norm_num)))
    (native37 hv hr hu hc)

end
end Thomson.Frame33.SideMid
#print axioms Thomson.Frame33.SideMid.native37
#print axioms Thomson.Frame33.SideMid.usable37
