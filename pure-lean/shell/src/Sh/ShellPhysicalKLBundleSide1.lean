import ShellPhysicalKLBundleSide0
import ShellPhysicalKLMenuInterval
import ShellPhysicalKLI07Rows
import ShellPhysicalKLI07Checks
import ShellPhysicalKLI12Rows
import ShellPhysicalKLI12Checks
import ShellPhysicalKLPlane
import ShellPhysicalKLI15Rows
import ShellPhysicalKLI15Checks

-- Begin ShellPhysicalKLI07Seal
namespace Thomson.PackedShell.I07
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem dir0 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 0) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht
theorem dir1 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 1) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 1) row1 scalar1 hx hy hz ht
theorem dir2 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 2) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht
theorem dir3 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 3) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 3) row3 scalar3 hx hy hz ht
theorem dir4 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 4) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 4) row4 scalar4 hx hy hz ht
theorem dir5 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 5) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 5) row5 scalar5 hx hy hz ht
theorem dir6 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 6) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 6) row6 scalar6 hx hy hz ht
theorem dir7 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 7) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 7) row7 scalar5 hx hy hz ht
theorem dir8 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 8) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht
theorem dir9 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 9) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 9) row9 scalar3 hx hy hz ht
theorem dir10 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 10) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht
theorem dir11 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 11) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 11) row11 scalar1 hx hy hz ht
theorem dir12 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 12) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 12) row12 scalar6 hx hy hz ht
theorem dir13 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 13) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 13) row13 scalar5 hx hy hz ht
theorem dir14 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 14) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 14) row14 scalar4 hx hy hz ht
theorem dir15 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 15) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 15) row15 scalar5 hx hy hz ht
theorem all_signs : ∀ f < 16, ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M f) x y z t :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := fun _ hv _ _ _ _ => polynomial_guard hv all_signs
open Stencil
theorem exact_price : sourceInside (pick 7) (Horizon.H 10737420) P M (Q (pick 7) Broad07.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 7) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 7 :=
  at_32 (n:=7) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I07
#print axioms Thomson.PackedShell.I07.pair_bound

-- Begin ShellPhysicalKLI12Seal
namespace Thomson.PackedShell.I12
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem dir0 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 0) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht
theorem dir1 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 1) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 1) row1 scalar1 hx hy hz ht
theorem dir2 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 2) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht
theorem dir3 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 3) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 3) row3 scalar1 hx hy hz ht
theorem dir4 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 4) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 4) row4 scalar4 hx hy hz ht
theorem dir5 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 5) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht
theorem dir6 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 6) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 6) row6 scalar1 hx hy hz ht
theorem dir7 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 7) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht
theorem dir8 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 8) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht
theorem dir9 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 9) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 9) row9 scalar1 hx hy hz ht
theorem dir10 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 10) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht
theorem dir11 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 11) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 11) row11 scalar1 hx hy hz ht
theorem dir12 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 12) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 12) row12 scalar1 hx hy hz ht
theorem dir13 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 13) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht
theorem dir14 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 14) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 14) row14 scalar4 hx hy hz ht
theorem dir15 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 15) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht
theorem all_signs : ∀ f < 16, ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M f) x y z t :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := fun _ hv _ _ _ _ => polynomial_guard hv all_signs
open Stencil
theorem exact_price : sourceInside (pick 12) (Horizon.H 10737420) P M (Q (pick 12) Broad12.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 12) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 12 :=
  at_32 (n:=12) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I12
#print axioms Thomson.PackedShell.I12.pair_bound

-- Begin ShellPhysicalKLI15Seal
namespace Thomson.PackedShell.I15
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem dir0 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 0) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht
theorem dir1 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 1) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 1) (by decide +kernel) (foldAnd_ok row1) hx hy hz ht
theorem dir2 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 2) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht
theorem dir3 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 3) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht
theorem dir4 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 4) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 4) (by decide +kernel) (foldAnd_ok row4) hx hy hz ht
theorem dir5 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 5) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht
theorem dir6 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 6) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht
theorem dir7 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 7) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht
theorem dir8 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 8) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht
theorem dir9 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 9) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht
theorem dir10 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 10) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht
theorem dir11 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 11) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 11) (by decide +kernel) (foldAnd_ok row11) hx hy hz ht
theorem dir12 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 12) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht
theorem dir13 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 13) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht
theorem dir14 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 14) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 14) (by decide +kernel) (foldAnd_ok row14) hx hy hz ht
theorem dir15 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 15) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht
theorem all_signs : ∀ f < 16, ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M f) x y z t :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)
theorem exact_guard : boundedAt P M guard := fun _ hv _ _ _ _ => polynomial_guard hv all_signs
open Stencil
theorem exact_price : sourceInside (pick 15) (Horizon.H 10737420) P M (Q (pick 15) Broad15.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 15) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 15 :=
  at_32 (n:=15) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I15
#print axioms Thomson.PackedShell.I15.pair_bound

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def sSide1 : Finset (Fin 55) := (insert 15 (insert 12 (insert 7 sSide0)))
theorem hSide1 : Covers sSide1 := (extend (i:=15) I15.pair_bound
    (extend (i:=12) I12.pair_bound
    (extend (i:=7) I07.pair_bound
    hSide0)))
#print axioms hSide1
end
end Thomson.PackedShell.Stencil.IntervalPool
