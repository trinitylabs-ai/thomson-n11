import ShellPhysicalKLPlane
import ShellPhysicalKLP40Rows
import ShellPhysicalKLChecks40
namespace Thomson.PackedShell.P40
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem dir0 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 0) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht
theorem dir1 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 1) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 1) row1 scalar1 hx hy hz ht
theorem dir2 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 2) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht
theorem dir3 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 3) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 3) row3 scalar3 hx hy hz ht
theorem dir4 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 4) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 4) row4 scalar4 hx hy hz ht
theorem dir5 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 5) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht
theorem dir6 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 6) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 6) row6 scalar6 hx hy hz ht
theorem dir7 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 7) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht
theorem dir8 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 8) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht
theorem dir9 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 9) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 9) row9 scalar9 hx hy hz ht
theorem dir10 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 10) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht
theorem dir11 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 11) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 11) row11 scalar11 hx hy hz ht
theorem dir12 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 12) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 12) row12 scalar12 hx hy hz ht
theorem dir13 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 13) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht
theorem dir14 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 14) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.on_orthant (signed_fit fitP fitM 14) row14 scalar14 hx hy hz ht
theorem dir15 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 15) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht
theorem all_signs : ∀ f < 16, ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M f) x y z t :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

theorem exact_guard : boundedAt P M guard := fun _ hv _ _ _ _ => polynomial_guard hv all_signs

open Stencil
def pairPolynomial := Q (pick 40) source

theorem exact_price : sourceInside (pick 40) full P M pairPolynomial :=
  of_source (valid_pick 40) fitP fitM good_q good_sq good_neg sq_low sq_high
    price_low price_high exact_angles exact_source exact_jet
    (scaled_tree (e:=pick 40) (by decide : 6 ≤ 8) exact_source.2.1)
    (scaled_jet (e:=pick 40) exact_jet.2.1)

theorem pair_bound {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    pairPolynomial (project (pick 40) (fun j => r*v j)) + (guard:ℝ)/2^42 ≤
      Native.cost (dot (Archive.chart r v (pick 40).i) (Archive.chart r v (pick 40).j)) :=
  broad (n:=40) (f:=source) (g:=guard) (by decide +kernel) exact_price exact_guard hv hr hu hc
end
end Thomson.PackedShell.P40
#print axioms Thomson.PackedShell.P40.exact_guard
#print axioms Thomson.PackedShell.P40.exact_price
#print axioms Thomson.PackedShell.P40.pair_bound
