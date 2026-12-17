import SideLateDisk
import SideMaskDelta
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLM01Rows
import ShellPhysicalKLM01Checks
import ShellPhysicalKLM49Rows
import ShellPhysicalKLM49Checks
import ShellPhysicalKLM52Rows
import ShellPhysicalKLM52Checks







namespace Thomson.PackedShell.M01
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
  Weight.thenShift step0 (Weight.everywhere (SideMask6.singleSquare reg1 fitP0 fitM0 fitP1 fitM1 pair1 rows1))
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.thenShift step1 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg2 Weight.Disk3.good fitP1 fitM1 fitP2 fitM2 lo2 hi2 rows2 pos2 diskReplay)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg3 Weight.Disk3.good fitP fitM fitP3 fitM3 lo3 hi3 rows3 pos3 diskReplay)
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Weight.Shift P M R4.P R4.M :=
  Weight.everywhere (SideMask6.singleSquare reg4 fitP fitM fitP4 fitM4 pair4 rows4)
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.thenShift step4 (Weight.everywhere (SideMask6.singleSquare reg5 fitP4 fitM4 fitP5 fitM5 pair5 rows5))
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.thenShift step5 (Weight.everywhere (SideMask6.singleSquare reg6 fitP5 fitM5 fitP6 fitM6 pair6 rows6))
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.thenShift step6 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg7 Weight.Disk3.good fitP6 fitM6 fitP7 fitM7 lo7 hi7 rows7 pos7 diskReplay)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.everywhere (SideMask6.singleSquare reg8 fitP fitM fitP8 fitM8 pair8 rows8)
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.thenShift step8 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg9 Weight.Disk3.good fitP8 fitM8 fitP9 fitM9 lo9 hi9 rows9 pos9 diskReplay)
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.everywhere (SideMask6.singleSquare reg10 fitP fitM fitP10 fitM10 pair10 rows10)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.thenShift step10 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg11 Weight.Disk3.good fitP10 fitM10 fitP11 fitM11 lo11 hi11 rows11 pos11 diskReplay)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.everywhere (SideMask6.singleSquare reg12 fitP fitM fitP12 fitM12 pair12 rows12)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.thenShift step12 (Weight.everywhere (SideMask6.singleSquare reg13 fitP12 fitM12 fitP13 fitM13 pair13 rows13))
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.everywhere (SideMask6.singleSquare reg14 fitP13 fitM13 fitP14 fitM14 pair14 rows14))
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.thenShift step14 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg15 Weight.Disk3.good fitP14 fitM14 fitP15 fitM15 lo15 hi15 rows15 pos15 diskReplay)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.everywhere (SideMask6.singleSquare reg16 fitP fitM fitP16 fitM16 pair16 rows16)
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg17 Weight.Disk3.good fitP16 fitM16 fitP17 fitM17 lo17 hi17 rows17 pos17 diskReplay)
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.everywhere (SideMask6.singleSquare reg18 fitP fitM fitP18 fitM18 pair18 rows18)
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.thenShift step18 (Weight.everywhere (SideMask6.singleSquare reg19 fitP18 fitM18 fitP19 fitM19 pair19 rows19))
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  Weight.thenShift step19 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg20 Weight.Disk3.good fitP19 fitM19 fitP20 fitM20 lo20 hi20 rows20 pos20 diskReplay)
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.everywhere (SideMask6.singleSquare reg21 fitP fitM fitP21 fitM21 pair21 rows21)
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.Disk3.from_stencil (valid_pick 1) exact_angles reg22 Weight.Disk3.good fitP21 fitM21 fitP22 fitM22 lo22 hi22 rows22 pos22 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R7.P,R7.M,step7, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP7 fitM7 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP9 fitM9 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP11 fitM11 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R15.P,R15.M,step15, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP15 fitM15 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP2 fitM2 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R17.P,R17.M,step17, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP17 fitM17 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R20.P,R20.M,step20, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP20 fitM20 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R22.P,R22.M,step22, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP22 fitM22 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R3.P,R3.M,step3, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP3 fitM3 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 1) (Horizon.H 16106128) P M (Q (pick 1) Broad01.source) :=
  Horizon.check_price (by decide : 0 < 16106128) (valid_pick 1) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (12/25) 1 :=
  sideOnDisk (n:=1) (j:=16106128) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.M01
#print axioms Thomson.PackedShell.M01.pair_bound







namespace Thomson.PackedShell.M49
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
  Weight.thenShift step0 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg1 Weight.Disk3.good fitP0 fitM0 fitP1 fitM1 lo1 hi1 rows1 pos1 diskReplay)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.everywhere (SideMask6.singleSquare reg2 fitP fitM fitP2 fitM2 pair2 rows2)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.thenShift step2 (Weight.everywhere (SideMask6.singleSquare reg3 fitP2 fitM2 fitP3 fitM3 pair3 rows3))
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Weight.Shift P M R4.P R4.M :=
  Weight.thenShift step3 (Weight.everywhere (SideMask6.singleSquare reg4 fitP3 fitM3 fitP4 fitM4 pair4 rows4))
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.thenShift step4 (Weight.everywhere (SideMask6.singleSquare reg5 fitP4 fitM4 fitP5 fitM5 pair5 rows5))
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.thenShift step5 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg6 Weight.Disk3.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 diskReplay)
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.everywhere (SideMask6.singleSquare reg7 fitP fitM fitP7 fitM7 pair7 rows7)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.thenShift step7 (Weight.everywhere (SideMask6.singleSquare reg8 fitP7 fitM7 fitP8 fitM8 pair8 rows8))
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.thenShift step8 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg9 Weight.Disk3.good fitP8 fitM8 fitP9 fitM9 lo9 hi9 rows9 pos9 diskReplay)
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg10 Weight.Disk3.good fitP fitM fitP10 fitM10 lo10 hi10 rows10 pos10 diskReplay)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.everywhere (SideMask6.singleSquare reg11 fitP fitM fitP11 fitM11 pair11 rows11)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.thenShift step11 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg12 Weight.Disk3.good fitP11 fitM11 fitP12 fitM12 lo12 hi12 rows12 pos12 diskReplay)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.everywhere (SideMask6.singleSquare reg13 fitP fitM fitP13 fitM13 pair13 rows13)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.everywhere (SideMask6.singleSquare reg14 fitP13 fitM13 fitP14 fitM14 pair14 rows14))
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.thenShift step14 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg15 Weight.Disk3.good fitP14 fitM14 fitP15 fitM15 lo15 hi15 rows15 pos15 diskReplay)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.everywhere (SideMask6.singleSquare reg16 fitP fitM fitP16 fitM16 pair16 rows16)
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg17 Weight.Disk3.good fitP16 fitM16 fitP17 fitM17 lo17 hi17 rows17 pos17 diskReplay)
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.everywhere (SideMask6.singleSquare reg18 fitP fitM fitP18 fitM18 pair18 rows18)
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.thenShift step18 (Weight.everywhere (SideMask6.singleSquare reg19 fitP18 fitM18 fitP19 fitM19 pair19 rows19))
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  Weight.thenShift step19 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg20 Weight.Disk3.good fitP19 fitM19 fitP20 fitM20 lo20 hi20 rows20 pos20 diskReplay)
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.everywhere (SideMask6.singleSquare reg21 fitP fitM fitP21 fitM21 pair21 rows21)
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.Disk3.from_stencil (valid_pick 49) exact_angles reg22 Weight.Disk3.good fitP21 fitM21 fitP22 fitM22 lo22 hi22 rows22 pos22 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP9 fitM9 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP10 fitM10 5) (by decide +kernel) (foldAnd_ok row5) hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R12.P,R12.M,step12, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP12 fitM12 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP10 fitM10 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP9 fitM9 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R15.P,R15.M,step15, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP15 fitM15 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP1 fitM1 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R17.P,R17.M,step17, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP17 fitM17 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R20.P,R20.M,step20, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP20 fitM20 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP10 fitM10 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R22.P,R22.M,step22, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP22 fitM22 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP10 fitM10 15) (by decide +kernel) (foldAnd_ok row15) hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 49) (Horizon.H 16106128) P M (Q (pick 49) Broad49.source) :=
  Horizon.check_price (by decide : 0 < 16106128) (valid_pick 49) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (12/25) 49 :=
  sideOnDisk (n:=49) (j:=16106128) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.M49
#print axioms Thomson.PackedShell.M49.pair_bound







namespace Thomson.PackedShell.M52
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
  Weight.thenShift step0 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg1 Weight.Disk3.good fitP0 fitM0 fitP1 fitM1 lo1 hi1 rows1 pos1 diskReplay)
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
  Weight.thenShift step3 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg4 Weight.Disk3.good fitP3 fitM3 fitP4 fitM4 lo4 hi4 rows4 pos4 diskReplay)
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.everywhere (SideMask6.singleSquare reg5 fitP fitM fitP5 fitM5 pair5 rows5)
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.thenShift step5 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg6 Weight.Disk3.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 diskReplay)
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.everywhere (SideMask6.singleSquare reg7 fitP fitM fitP7 fitM7 pair7 rows7)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.thenShift step7 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg8 Weight.Disk3.good fitP7 fitM7 fitP8 fitM8 lo8 hi8 rows8 pos8 diskReplay)
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.everywhere (SideMask6.singleSquare reg9 fitP fitM fitP9 fitM9 pair9 rows9)
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.thenShift step9 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg10 Weight.Disk3.good fitP9 fitM9 fitP10 fitM10 lo10 hi10 rows10 pos10 diskReplay)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg11 Weight.Disk3.good fitP fitM fitP11 fitM11 lo11 hi11 rows11 pos11 diskReplay)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.everywhere (SideMask6.singleSquare reg12 fitP fitM fitP12 fitM12 pair12 rows12)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.thenShift step12 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg13 Weight.Disk3.good fitP12 fitM12 fitP13 fitM13 lo13 hi13 rows13 pos13 diskReplay)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.everywhere (SideMask6.singleSquare reg14 fitP fitM fitP14 fitM14 pair14 rows14)
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.thenShift step14 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg15 Weight.Disk3.good fitP14 fitM14 fitP15 fitM15 lo15 hi15 rows15 pos15 diskReplay)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.everywhere (SideMask6.singleSquare reg16 fitP fitM fitP16 fitM16 pair16 rows16)
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg17 Weight.Disk3.good fitP16 fitM16 fitP17 fitM17 lo17 hi17 rows17 pos17 diskReplay)
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.everywhere (SideMask6.singleSquare reg18 fitP fitM fitP18 fitM18 pair18 rows18)
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.thenShift step18 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg19 Weight.Disk3.good fitP18 fitM18 fitP19 fitM19 lo19 hi19 rows19 pos19 diskReplay)
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  Weight.everywhere (SideMask6.singleSquare reg20 fitP fitM fitP20 fitM20 pair20 rows20)
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.thenShift step20 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg21 Weight.Disk3.good fitP20 fitM20 fitP21 fitM21 lo21 hi21 rows21 pos21 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R1.P,R1.M,step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 0) row0 scalar0 hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 4) row4 scalar1 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R8.P,R8.M,step8, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP8 fitM8 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP10 fitM10 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP11 fitM11 7) (by decide +kernel) (foldAnd_ok row7) hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R13.P,R13.M,step13, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP13 fitM13 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R15.P,R15.M,step15, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP15 fitM15 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R17.P,R17.M,step17, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP17 fitM17 10) row10 scalar10 hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 11) row11 scalar1 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R19.P,R19.M,step19, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP19 fitM19 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R11.P,R11.M,step11, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP11 fitM11 13) (by decide +kernel) (foldAnd_ok row13) hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R2.P,R2.M,step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 14) row14 scalar1 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R21.P,R21.M,step21, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP21 fitM21 15) row15 scalar5 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 52) (Horizon.H 16106128) P M (Q (pick 52) Broad52.source) :=
  Horizon.check_price (by decide : 0 < 16106128) (valid_pick 52) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (12/25) 52 :=
  sideOnDisk (n:=52) (j:=16106128) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.M52
#print axioms Thomson.PackedShell.M52.pair_bound
