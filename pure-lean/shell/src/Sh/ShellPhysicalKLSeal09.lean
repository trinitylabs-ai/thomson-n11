import ShellPhysicalKLSparseCore
import ShellPhysicalKLP09One
import ShellPhysicalKLP09Rows
import ShellPhysicalKLChecks09
namespace Thomson.PackedShell.P09
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution Stencil
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem signs : ∀ f < 16, foldAnd (fun i => trial (signed P M f) i guard) 21 = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) batch21)

theorem exact_guard : boundedAt P M guard :=
  of_trials fitP fitM (by decide +kernel) fun f hf => foldAnd_ok (signs f hf)

def pairPolynomial := Q (pick 9) source

theorem exact_price : sourceInside (pick 9) full P M pairPolynomial :=
  of_source (valid_pick 9) fitP fitM good_q good_sq good_neg sq_low sq_high
    price_low price_high exact_angles exact_source exact_jet
    (scaled_tree (e:=pick 9) (by decide : 6 ≤ 8) exact_source.2.1)
    (scaled_jet (e:=pick 9) exact_jet.2.1)

theorem pair_bound {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    pairPolynomial (project (pick 9) (fun j => r*v j)) + (guard:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 9).i) (Archive.chart r v (pick 9).j)) :=
  broad (n:=9) (f:=source) (g:=guard) (by decide +kernel) exact_price exact_guard hv hr hu hc
end
end Thomson.PackedShell.P09
#print axioms Thomson.PackedShell.P09.exact_guard
#print axioms Thomson.PackedShell.P09.exact_price
#print axioms Thomson.PackedShell.P09.pair_bound
