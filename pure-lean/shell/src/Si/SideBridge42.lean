import SideBandPrice
import SideCopySign
import EarlyJetPrice74Final

namespace Thomson.Frame33.Parity
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical Thomson.BridgeMove
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

/-- Only the original nearest pose is required to satisfy the copy inequalities.
The other three poses contribute energy and cap bounds via transport. -/
theorem coneBand {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 37/50)
    (hL : b ≤ L) (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne L n)
    (h : ∀ (r : ℝ) (x : V19), a ≤ r → r ≤ b → lengthSq x = 1 →
      Literal.Cone r (Frame.push (A change) x) →
      4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (sign change s x)) r)) :
    RootCover.Band a b := by
  intro p hmin hlo hhi
  obtain ⟨r,hr,ht,⟨w⟩⟩ := registration_interval hmin.1 ha hb hlo hhi (ha.le.trans hab)
  obtain ⟨x,hx,hw⟩ := push_surj normal (x:=w.unitDirection) w.unitDirection_unit
  have hc : Literal.Cone r (Frame.push (A change) x) := by
    rw [hw]
    exact Literal.cone w
  have each (s : D) :
      r^2 * Blossom.normalized (c all (sign change s x)) r ≤
        (1/1000000:ℝ) + 138/10^6 := by
    obtain ⟨o,ho,hd⟩ := four s
    have nc := nearby normal ho hd hx w.pos.le (ht.trans (hb.trans (by norm_num)))
    rw [hw] at nc
    obtain ⟨hcap,he⟩ := (act ho).transported cap hmin w nc
    have hy := (normsign change s x).trans hx
    have hv := (normpush _ (orth normal) _).trans hy
    have tr := transfer_at hy w.pos.le (ht.trans (hb.trans (by norm_num))) hcap
      (fun n => hp n w.pos.le (ht.trans hL) hv hcap)
    exact tr.trans (add_le_add_left (sub_le_iff_le_add'.mpr he) _)
  have total := sum_le_sum (s:=univ) fun s _ => each s
  rw [← mul_sum] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,D] at total
  exact False.elim ((not_le_of_gt (h r x hr ht hx hc)) (total.trans (by norm_num)))

end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.coneBand
