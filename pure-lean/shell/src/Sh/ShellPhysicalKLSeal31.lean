import ShellPhysicalKLProfile
import ShellPhysicalKLP31Rows
import ShellPhysicalKLChecks31
namespace Thomson.PackedShell.P31
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution Stencil
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem signs : ∀ f < 16, Profile.profile (signed P M f) (lanes f) = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit row0) row1) row2) row3) row4) row5) row6) row7) row8) row9) row10) row11) row12) row13) row14) row15)
theorem guards : ∀ f < 16, Profile.good (lanes f) guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit scalar0) scalar1) scalar2) scalar3) scalar4) scalar5) scalar6) scalar7) scalar8) scalar9) scalar10) scalar11) scalar12) scalar13) scalar14) scalar15)

theorem exact_guard : boundedAt P M guard := by
  intro v hv x y z t hx hy hz ht
  exact polynomial_guard hv (fun f hf _ _ _ _ hx' hy' hz' ht' =>
    Profile.on_orthant (signed_fit fitP fitM f) (signs f hf) (guards f hf)
      hx' hy' hz' ht') hx hy hz ht

def pairPolynomial := Q (pick 31) source

theorem exact_price : sourceInside (pick 31) full P M pairPolynomial :=
  of_source (valid_pick 31) fitP fitM good_q good_sq good_neg sq_low sq_high
    price_low price_high exact_angles exact_source exact_jet
    (scaled_tree (e:=pick 31) (by decide : 6 ≤ 8) exact_source.2.1)
    (scaled_jet (e:=pick 31) exact_jet.2.1)

theorem pair_bound {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    pairPolynomial (project (pick 31) (fun j => r*v j)) + (guard:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 31).i) (Archive.chart r v (pick 31).j)) :=
  broad (n:=31) (f:=source) (g:=guard) (by decide +kernel) exact_price exact_guard hv hr hu hc
end
end Thomson.PackedShell.P31
#print axioms Thomson.PackedShell.P31.exact_guard
#print axioms Thomson.PackedShell.P31.exact_price
#print axioms Thomson.PackedShell.P31.pair_bound
