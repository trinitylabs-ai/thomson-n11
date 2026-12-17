import SideDisk3Proof
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove

theorem sideOnDisk {n : Fin 55} {b d : Bank} {j : ℕ} {L : ℝ}
    (hj : 0 < j) (hL : L ≤ 740000000002/10^12) (htop : (1+2/10^12)*L^2 ≤ (Horizon.H j)^2)
    (hg : (menu n).guard ≤ 2^40)
    (hc : sourceInside (pick n) (Horizon.H j) b d (Q (pick n) (menu n).source))
    (ht : ∀ f < 16, Weight.Sign b d f (menu n).guard) : SideOne L n := by
  intro r v hr hu hv hcap
  rw [Packet.localPrice,Packet.price_eq (menu_test n) (pick n)]
  have hpos : 0 < Horizon.H j := by unfold Horizon.H; positivity
  exact Weight.price_at hg hpos hc ht hv hr (hu.trans hL) hcap
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans htop)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.sideOnDisk
