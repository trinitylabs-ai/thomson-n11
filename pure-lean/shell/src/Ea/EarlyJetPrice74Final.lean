import ShellPhysicalKLMenuInterval
import BatchParity
import EarlyJetPrice74Bridge
import EarlyJetPrice74Certified

namespace Thomson.EarlyJet.Price74
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open PackedShell.Stencil Frame33 BridgeMove
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000

/-- Each packet need only be valid on the radius interval requested. -/
def IntervalPaid (a b : ℝ) : Prop :=
  ∀ {r : ℝ} {v : Dir}, a ≤ r → r ≤ b → lengthSq v = 1 →
    Cap (N11Shell.shellChart r v) (5668513/10000000) →
    ∀ n, (menu n).localPrice n v r ≤ term n v r

/-- All 55 channel maps, the exact rational-to-dyadic price comparison,
and one constant, gradient and travel fee. -/
theorem transfer_at
    {x : Dir} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x)) (5668513/10000000))
    (hp : ∀ n, (menu n).localPrice n (Frame.push (Parity.A Parity.change) x) r ≤
      term n (Frame.push (Parity.A Parity.change) x) r) :
    r^2*Blossom.normalized (c all x) r ≤
      energy (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x))
        - comparisonU + 138/10^6 :=
  transfer_data menu_test Parity.normal (fun n => (audited n).2.2)
    (fun n => (audited n).2.1) fees hx hr hu hc hp

theorem transfer (hpaid : ∀ n, (menu n).Paid n)
    {x : Dir} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x)) (5668513/10000000)) :
    r^2*Blossom.normalized (c all x) r ≤
      energy (N11Shell.shellChart r (Frame.push (Parity.A Parity.change) x))
        - comparisonU + 138/10^6 :=
  transfer_at hx hr hu hc fun n => Packet.bound (hpaid n)
    ((Parity.normpush _ (Parity.orth Parity.normal) x).trans hx) hr hu hc

/-- Of 139e−6 the scalar proof consumes 138e−6. The remaining 1e−6
is the physical transport fee. The same unit vector indexes all 55 terms. -/
theorem average_at {a b : ℝ} (hpaid : IntervalPaid a b)
    (ha : 0 ≤ a) (hb : b ≤ 740000000002/10^12)
    (h : ∀ (r : ℝ) (x : Dir), a ≤ r → r ≤ b → lengthSq x = 1 →
      4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r)) :
    Parity.Cost Parity.change a b := by
  intro r x hr hu hx hc
  have step (s : Parity.D) :
      r^2 * Blossom.normalized (c all (Parity.sign Parity.change s x)) r ≤
        energy (Parity.point Parity.change r x s) - comparisonU + 138/10^6 := by
    have hy := (Parity.normsign Parity.change s x).trans hx
    have hv := (Parity.normpush _ (Parity.orth Parity.normal) _).trans hy
    exact transfer_at hy (ha.trans hr) (hu.trans hb) (hc s) (hpaid hr hu hv (hc s))
  have hs := sum_le_sum (s := univ) fun s _ => step s
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Parity.D] at hs
  linarith only [hs,h r x hr hu hx]

theorem average (hpaid : ∀ n, (menu n).Paid n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 740000000002/10^12)
    (h : ∀ (r : ℝ) (x : Dir), a ≤ r → r ≤ b → lengthSq x = 1 →
      4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r)) :
    Parity.Cost Parity.change a b := by
  refine average_at ?_ ha hb h
  intro r v hr hu hv hc n
  exact Packet.bound (hpaid n) hv (ha.trans hr) (hu.trans hb) hc

end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.transfer
#print axioms Thomson.EarlyJet.Price74.average
#print axioms Thomson.EarlyJet.Price74.average_at
namespace Thomson.EarlyJet.Price74
open Finset Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open PackedShell.Stencil Frame33

/-- The single four-way polynomial comparison still needed on the first
five low-band grid cells. -/
def Goal32 : Prop :=
  ∀ (r : ℝ) (x : Dir), 11/50 ≤ r → r ≤ 8/25 → lengthSq x = 1 →
    4*(139/10^6) < r^2*(∑ s, Blossom.normalized (c all (Parity.sign Parity.change s x)) r)

theorem price32 (h : ∀ n, IntervalOne n) : IntervalPaid (11/50) (8/25) := together h

theorem cost32 (hp : ∀ n, IntervalOne n) (h : Goal32) :
    Parity.Cost Parity.change (11/50) (8/25) :=
  average_at (price32 hp) (by norm_num) (by norm_num) h

theorem band32 (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, IntervalOne n) (h : Goal32) : RootCover.Band (11/50) (8/25) :=
  Parity.band Parity.normal Parity.four cap (by norm_num) (by norm_num) (by norm_num) (cost32 hp h)

theorem grid32 (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, IntervalOne n) (h : Goal32) :
    ∀ k : ℕ, k ≤ 4 → RootCover.Band (RootCover.grid 50 11 k) (RootCover.grid 50 11 (k+1)) :=
  Parity.toLow cap (cost32 hp h)
end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.band32
#print axioms Thomson.EarlyJet.Price74.grid32
