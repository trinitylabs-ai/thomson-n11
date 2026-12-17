import ShellPhysicalKLBundleSide2
import ShellPhysicalKLMenuInterval
import ShellPhysicalKLI33Rows
import ShellPhysicalKLI33Checks
import ShellPhysicalKLPlane
import ShellPhysicalKLI34Rows
import ShellPhysicalKLI34Checks
import ShellPhysicalKLI38Rows
import ShellPhysicalKLI38Checks

-- Begin ShellPhysicalKLI33Seal
namespace Thomson.PackedShell.I33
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
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 1) row1 scalar4 hx hy hz ht
theorem dir2 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 2) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht
theorem dir3 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 3) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 3) row3 scalar4 hx hy hz ht
theorem dir4 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 4) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 4) row4 scalar4 hx hy hz ht
theorem dir5 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 5) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht
theorem dir6 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 6) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 6) row6 scalar4 hx hy hz ht
theorem dir7 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 7) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht
theorem dir8 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 8) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht
theorem dir9 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 9) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 9) row9 scalar4 hx hy hz ht
theorem dir10 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 10) x y z t :=
  fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP fitM 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht
theorem dir11 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 11) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 11) row11 scalar4 hx hy hz ht
theorem dir12 : ∀ x y z t, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      z ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → (guard:ℝ) ≤ price (signed P M 12) x y z t :=
  fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP fitM 12) row12 scalar4 hx hy hz ht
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
theorem exact_price : sourceInside (pick 33) (Horizon.H 10737420) P M (Q (pick 33) Broad33.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 33) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 33 :=
  at_32 (n:=33) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I33
#print axioms Thomson.PackedShell.I33.pair_bound

-- Begin ShellPhysicalKLI34Seal
namespace Thomson.PackedShell.I34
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
theorem exact_price : sourceInside (pick 34) (Horizon.H 10737420) P M (Q (pick 34) Broad34.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 34) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 34 :=
  at_32 (n:=34) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I34
#print axioms Thomson.PackedShell.I34.pair_bound

-- Begin ShellPhysicalKLI38Seal
namespace Thomson.PackedShell.I38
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
theorem exact_price : sourceInside (pick 38) (Horizon.H 10737420) P M (Q (pick 38) Broad38.source) :=
  Horizon.check_price (by decide : 0 < 10737420) (valid_pick 38) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : IntervalOne 38 :=
  at_32 (n:=38) (by decide +kernel) exact_price exact_guard
end
end Thomson.PackedShell.I38
#print axioms Thomson.PackedShell.I38.pair_bound

namespace Thomson.PackedShell.Stencil.IntervalPool
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def sSide3 : Finset (Fin 55) := (insert 38 (insert 34 (insert 33 sSide2)))
theorem hSide3 : Covers sSide3 := (extend (i:=38) I38.pair_bound
    (extend (i:=34) I34.pair_bound
    (extend (i:=33) I33.pair_bound
    hSide2)))
#print axioms hSide3
end
end Thomson.PackedShell.Stencil.IntervalPool
