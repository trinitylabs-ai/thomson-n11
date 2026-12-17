import SideLateDisk
import SideMaskDelta
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLS38Rows
import ShellPhysicalKLS38Checks
import ShellPhysicalKLS16Rows
import ShellPhysicalKLS16Checks







namespace Thomson.PackedShell.S38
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
  Weight.everywhere (SideMask6.singleSquare reg0 fitP fitM fitP0 fitM0 pair0 rows0)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  Weight.everywhere (SideMask6.singleSquare reg1 fitP fitM fitP1 fitM1 pair1 rows1)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.everywhere (SideMask6.singleSquare reg2 fitP fitM fitP2 fitM2 pair2 rows2)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.thenShift step2 (Weight.Disk3.from_stencil (valid_pick 38) exact_angles reg3 Weight.Disk3.good fitP2 fitM2 fitP3 fitM3 lo3 hi3 rows3 pos3 diskReplay)
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Weight.Shift P M R4.P R4.M :=
  Weight.everywhere (SideMask6.singleSquare reg4 fitP fitM fitP4 fitM4 pair4 rows4)
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.everywhere (SideMask6.singleSquare reg5 fitP fitM fitP5 fitM5 pair5 rows5)
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.thenShift step5 (Weight.Disk3.from_stencil (valid_pick 38) exact_angles reg6 Weight.Disk3.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 diskReplay)
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.everywhere (SideMask6.singleSquare reg7 fitP fitM fitP7 fitM7 pair7 rows7)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.thenShift step7 (Weight.Disk3.from_stencil (valid_pick 38) exact_angles reg8 Weight.Disk3.good fitP7 fitM7 fitP8 fitM8 lo8 hi8 rows8 pos8 diskReplay)
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.everywhere (SideMask6.singleSquare reg9 fitP fitM fitP9 fitM9 pair9 rows9)
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.thenShift step9 (Weight.Disk3.from_stencil (valid_pick 38) exact_angles reg10 Weight.Disk3.good fitP9 fitM9 fitP10 fitM10 lo10 hi10 rows10 pos10 diskReplay)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.everywhere (SideMask6.singleSquare reg11 fitP fitM fitP11 fitM11 pair11 rows11)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.everywhere (SideMask6.singleSquare reg12 fitP fitM fitP12 fitM12 pair12 rows12)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.everywhere (SideMask6.singleSquare reg13 fitP fitM fitP13 fitM13 pair13 rows13)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.Disk3.from_stencil (valid_pick 38) exact_angles reg14 Weight.Disk3.good fitP13 fitM13 fitP14 fitM14 lo14 hi14 rows14 pos14 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 2) row2 scalar8 hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R8.P,R8.M,step8, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP8 fitM8 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP10 fitM10 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP11 fitM11 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R12.P,R12.M,step12, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP12 fitM12 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R14.P,R14.M,step14, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP14 fitM14 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 38) (Horizon.H 24830280) P M (Q (pick 38) Broad38.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 38) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (37/50) 38 :=
  sideOnDisk (n:=38) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.S38
#print axioms Thomson.PackedShell.S38.pair_bound







namespace Thomson.PackedShell.S16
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
  Weight.everywhere (SideMask6.singleSquare reg0 fitP fitM fitP0 fitM0 pair0 rows0)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  (Weight.Disk3.from_stencil (valid_pick 16) exact_angles reg1 Weight.Disk3.good fitP fitM fitP1 fitM1 lo1 hi1 rows1 pos1 diskReplay)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.everywhere (SideMask6.singleSquare reg2 fitP fitM fitP2 fitM2 pair2 rows2)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.everywhere (SideMask6.singleSquare reg3 fitP fitM fitP3 fitM3 pair3 rows3)
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Weight.Shift P M R4.P R4.M :=
  Weight.everywhere (SideMask6.singleSquare reg4 fitP fitM fitP4 fitM4 pair4 rows4)
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.everywhere (SideMask6.singleSquare reg5 fitP fitM fitP5 fitM5 pair5 rows5)
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.thenShift step5 (Weight.Disk3.from_stencil (valid_pick 16) exact_angles reg6 Weight.Disk3.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 diskReplay)
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.everywhere (SideMask6.singleSquare reg7 fitP fitM fitP7 fitM7 pair7 rows7)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.thenShift step7 (Weight.Disk3.from_stencil (valid_pick 16) exact_angles reg8 Weight.Disk3.good fitP7 fitM7 fitP8 fitM8 lo8 hi8 rows8 pos8 diskReplay)
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.everywhere (SideMask6.singleSquare reg9 fitP fitM fitP9 fitM9 pair9 rows9)
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.everywhere (SideMask6.singleSquare reg10 fitP fitM fitP10 fitM10 pair10 rows10)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.thenShift step10 (Weight.Disk3.from_stencil (valid_pick 16) exact_angles reg11 Weight.Disk3.good fitP10 fitM10 fitP11 fitM11 lo11 hi11 rows11 pos11 diskReplay)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.everywhere (SideMask6.singleSquare reg12 fitP fitM fitP12 fitM12 pair12 rows12)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.thenShift step12 (Weight.Disk3.from_stencil (valid_pick 16) exact_angles reg13 Weight.Disk3.good fitP12 fitM12 fitP13 fitM13 lo13 hi13 rows13 pos13 diskReplay)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.everywhere (SideMask6.singleSquare reg14 fitP fitM fitP14 fitM14 pair14 rows14)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R8.P,R8.M,step8, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP8 fitM8 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP9 fitM9 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP11 fitM11 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R13.P,R13.M,step13, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP13 fitM13 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R14.P,R14.M,step14, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP14 fitM14 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 16) (Horizon.H 24830280) P M (Q (pick 16) Broad16.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 16) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (37/50) 16 :=
  sideOnDisk (n:=16) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.S16
#print axioms Thomson.PackedShell.S16.pair_bound
