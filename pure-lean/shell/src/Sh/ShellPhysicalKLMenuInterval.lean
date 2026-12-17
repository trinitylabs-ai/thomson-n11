import ShellPhysicalKLMenu
import ShellPhysicalKLMenuData
import ShellPhysicalKLHorizon
import ShellPhysicalKLSealProfiles
import ShellPhysicalKLSeal24
import ShellPhysicalKLSeal40
import ShellPhysicalKLSeal47

-- ShellPhysicalKLMenuIntervalBase

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000

/-- Use the same literal sextics and guards under any of the Bernstein
domain decompositions. The physical radius and direction remain common. -/
def IntervalOne (n : Fin 55) : Prop :=
  ∀ {r : ℝ} {v : Fin 19 → ℝ}, 11/50 ≤ r → r ≤ 8/25 → lengthSq v = 1 →
    Cap (N11Shell.shellChart r v) (5668513/10000000) →
    (menu n).localPrice n v r ≤ term n v r

theorem of_broad {n : Fin 55} (h : (menu n).Paid n) : IntervalOne n :=
  fun hl hu hv hc => Packet.bound h hv ((by norm_num : (0:ℝ) ≤ 11/50).trans hl)
    (hu.trans (by norm_num)) hc

theorem at_32 {n : Fin 55} {b d : Bank}
    (hg : (menu n).guard ≤ 2^40)
    (hc : sourceInside (pick n) (Horizon.H 10737420) b d (Q (pick n) (menu n).source))
    (ht : boundedAt b d (menu n).guard) : IntervalOne n := by
  intro r v hr hu hv hcap
  have hn := (by norm_num : (0:ℝ) ≤ 11/50).trans hr
  have hh : (1+2/10^12)*r^2 ≤ (Horizon.H 10737420)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 2) (by norm_num)).trans ?_
    norm_num [Horizon.H]
  rw [Packet.localPrice,Packet.price_eq (menu_test n) (pick n)]
  exact Horizon.transfer (by decide : 0 < 10737420) hg hc ht hv hn
    (hu.trans (by norm_num)) hcap hh

theorem together (h : ∀ n, IntervalOne n) :
    ∀ {r : ℝ} {v : Fin 19 → ℝ}, 11/50 ≤ r → r ≤ 8/25 → lengthSq v = 1 →
      Cap (N11Shell.shellChart r v) (5668513/10000000) →
      ∀ n, (menu n).localPrice n v r ≤ term n v r :=
  fun hl hu hv hc n => h n hl hu hv hc

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.at_32
#print axioms Thomson.PackedShell.Stencil.together

-- ShellPhysicalKLMenuPaid8
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def verified8 : Finset (Fin 55) := {2,9,24,31,32,40,44,47}
theorem verified8_paid : ∀i∈verified8, (menu i).Paid i := by
  intro i hi
  simp only [verified8,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨menu_test 2, by intro v hv r hr hu hc; exact P02.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 9, by intro v hv r hr hu hc; exact P09.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 24, by intro v hv r hr hu hc; exact P24.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 31, by intro v hv r hr hu hc; exact P31.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 32, by intro v hv r hr hu hc; exact P32.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 40, by intro v hv r hr hu hc; exact P40.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 44, by intro v hv r hr hu hc; exact P44.pair_bound hv hr hu hc⟩
  · exact ⟨menu_test 47, by intro v hv r hr hu hc; exact P47.pair_bound hv hr hu hc⟩

theorem verified8_price {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r)
    (hu : r ≤ 740000000002/10^12) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    (∑ i ∈ verified8, (menu i).localPrice i v r) + (∑ i ∈ verified8ᶜ, term i v r) ≤
        energy (N11Shell.shellChart r v) + 33/10^11 :=
  listed verified8_paid hv hr hu hc
end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.verified8_price
