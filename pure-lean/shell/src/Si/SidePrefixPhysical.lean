import SidePrefixBridge

namespace Thomson.Frame33.Parity
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical Thomson.BridgeMove
open Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.PackedShell.Stencil N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

theorem prefix_registration {p : Configuration 11} (hp : Competitive p)
    (hl : (69/100:ℝ)^2 ≤ sInf (orbitAngleSquares p))
    (hu : sInf (orbitAngleSquares p) ≤ (1170599/1600000:ℝ)^2) :
    ∃ (r : ℝ) (y : Configuration 11), 69/100 ≤ r ∧ r ≤ 14631/20000 ∧
      move p y ≤ (1170599/1600000 - 14631/20000:ℝ)^2 ∧ Nonempty (Registered y r) := by
  by_cases h : sInf (orbitAngleSquares p) ≤ (14631/20000:ℝ)^2
  · obtain ⟨r,a,b,w⟩ := registration_interval hp.1 (by norm_num) (by norm_num) hl h (by norm_num)
    refine ⟨r,p,a,b,?_,w⟩
    simp [move,BridgeMove.D,sqDistance]
    <;> norm_num
  obtain ⟨y,hy,hr,hm⟩ := ShellPhysical.arc_interval hp.1 (by norm_num) (by norm_num)
    (by norm_num) (not_le.mp h).le hu
  exact ⟨_,y,by norm_num,le_rfl,hm,registration hy (by norm_num) (by norm_num) hr⟩

def PrefixCaps (r : ℝ) (x : V19) : Prop :=
  ∀ s : D, Cap (N11Shell.shellChart r (Frame.push (A change) (sign change s x))) (5668513/10000000)

def PrefixBound : Prop :=
  ∀ (r : ℝ) (x : V19), 69/100 ≤ r → r ≤ 14631/20000 → lengthSq x = 1 →
    Live r (Frame.push (A change) x) → PrefixCaps r x →
      4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (sign change s x)) r)

/-- A single full-angle certificate suffices on the shorter interval.
For the thin outer part only the original minimizing configuration is stationary. -/
theorem prefix_band (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, SideOne (14631/20000) n) (h : PrefixBound) :
    RootCover.Band (69/100) (1170599/1600000) := by
  intro p hmin hlo hhi
  obtain ⟨r,y,hr,ht,hm,⟨w⟩⟩ := prefix_registration hmin hlo hhi
  obtain ⟨x,hx,hw⟩ := push_surj normal (x:=w.unitDirection) w.unitDirection_unit
  have hc : Live r (Frame.push (A change) x) := by
    rw [hw]
    exact livePhysical w ((by norm_num : (1/4:ℝ) ≤ 69/100).trans hr)
  have each (s : D) :
      Cap (N11Shell.shellChart r (Frame.push (A change) (sign change s x))) (5668513/10000000) ∧
      r^2 * Blossom.normalized (c all (sign change s x)) r ≤
        (1/1000000:ℝ) + 138/10^6 := by
    obtain ⟨o,ho,hd⟩ := tight_four s
    have nc := tight_near normal ho hd hx w.pos.le (ht.trans (by norm_num))
    rw [hw] at nc
    obtain ⟨hcap,he⟩ := (act ho).tightTransport cap hmin hm w nc
    have hy := (normsign change s x).trans hx
    have hv := (normpush _ (orth normal) _).trans hy
    have tr := transfer_at hy w.pos.le (ht.trans (by norm_num)) hcap
      (fun n => hp n w.pos.le ht hv hcap)
    exact ⟨hcap,tr.trans (add_le_add_left (sub_le_iff_le_add'.mpr he) _)⟩
  have total := sum_le_sum (s:=univ) fun s _ => (each s).2
  rw [← mul_sum] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,D] at total
  exact False.elim ((not_le_of_gt (h r x hr ht hx hc (fun s => (each s).1))) (total.trans (by norm_num)))
end
end Thomson.Frame33.Parity
#print axioms Thomson.Frame33.Parity.prefix_registration
#print axioms Thomson.Frame33.Parity.prefix_band
