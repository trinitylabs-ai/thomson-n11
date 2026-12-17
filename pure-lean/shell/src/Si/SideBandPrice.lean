import ShellPhysicalKLMenuInterval

namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove

def SideOne (L : ℝ) (n : Fin 55) : Prop :=
  ∀ {r : ℝ} {v : Fin 19 → ℝ}, 0 ≤ r → r ≤ L → lengthSq v = 1 →
    Cap (N11Shell.shellChart r v) (5668513/10000000) →
    (menu n).localPrice n v r ≤ term n v r

theorem narrowSide {n : Fin 55} {a b : ℝ} (hab : a ≤ b)
    (h : SideOne b n) : SideOne a n :=
  fun hl hu hv hc => h hl (hu.trans hab) hv hc

theorem sideBroad {n : Fin 55} {L : ℝ} (hL : L ≤ 740000000002 / 10^12)
    (h : (menu n).Paid n) : SideOne L n :=
  fun hl hu hv hc => Packet.bound h hv hl (hu.trans hL) hc

theorem sideTransfer {n : Fin 55} {L : ℝ} {b d : Bank} {j : ℕ}
    (hj : 0 < j) (hL : L ≤ 1) (htop : (1+2/10^12)*L^2 ≤ (Horizon.H j)^2)
    (hg : (menu n).guard ≤ 2^40)
    (hc : sourceInside (pick n) (Horizon.H j) b d (Q (pick n) (menu n).source))
    (ht : boundedAt b d (menu n).guard) : SideOne L n := by
  intro r v hr hu hv hcap
  rw [Packet.localPrice,Packet.price_eq (menu_test n) (pick n)]
  exact Horizon.transfer hj hg hc ht hv hr (hu.trans hL) hcap
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans htop)

end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.sideTransfer
#print axioms Thomson.PackedShell.Stencil.narrowSide
#print axioms Thomson.PackedShell.Stencil.sideBroad
