import SideBandPrice
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import SideDisk3Proof
import ShellPhysicalKLJ33Rows
import ShellPhysicalKLJ33Checks
import ShellPhysicalKLPlane
import ShellPhysicalKLJ13Rows
import ShellPhysicalKLJ13Checks





namespace Thomson.PackedShell.J33
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem fitP0 : FitsBank R0.P := foldAnd_ok boundedP0
theorem fitM0 : FitsBank R0.M := foldAnd_ok boundedM0
theorem step0 : Weight.Shift P M R0.P R0.M :=
  (Weight.Disk3.from_stencil (valid_pick 33) exact_angles reg0 Weight.Disk3.good fitP fitM fitP0 fitM0 lo0 hi0 rows0 pos0 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 9) row9 scalar3 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 11) row11 scalar1 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 12) row12 scalar6 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 14) row14 scalar4 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 33) (Horizon.H 14092862) P M (Q (pick 33) Broad33.source) :=
  Horizon.check_price (by decide : 0 < 14092862) (valid_pick 33) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (21/50) 33 :=
  atDisk42 (n:=33) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.J33
#print axioms Thomson.PackedShell.J33.pair_bound






namespace Thomson.PackedShell.J13
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove Sparse Convolution
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem fitP : FitsBank P := foldAnd_ok boundedP
theorem fitM : FitsBank M := foldAnd_ok boundedM
theorem fitP0 : FitsBank R0.P := foldAnd_ok boundedP0
theorem fitM0 : FitsBank R0.M := foldAnd_ok boundedM0
theorem step0 : Weight.Shift P M R0.P R0.M :=
  Weight.everywhere (Reserve.from_stencil (valid_pick 13) exact_angles reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  Weight.thenShift step0 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg1 Weight.Disk3.good fitP0 fitM0 fitP1 fitM1 lo1 hi1 rows1 pos1 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 1) (by decide +kernel) (foldAnd_ok row1) hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 3) (by decide +kernel) (foldAnd_ok row3) hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 4) (by decide +kernel) (foldAnd_ok row4) hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 6) (by decide +kernel) (foldAnd_ok row6) hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 9) (by decide +kernel) (foldAnd_ok row9) hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 11) (by decide +kernel) (foldAnd_ok row11) hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 12) (by decide +kernel) (foldAnd_ok row12) hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 14) (by decide +kernel) (foldAnd_ok row14) hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 13) (Horizon.H 14092862) P M (Q (pick 13) Broad13.source) :=
  Horizon.check_price (by decide : 0 < 14092862) (valid_pick 13) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (21/50) 13 :=
  atDisk42 (n:=13) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.J13
#print axioms Thomson.PackedShell.J13.pair_bound
