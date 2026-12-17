import SideLateDisk
import SideMaskProof42
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLM30Rows
import ShellPhysicalKLM30Checks
import ShellPhysicalKLM35Rows
import ShellPhysicalKLM35Checks







namespace Thomson.PackedShell.M30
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
  Weight.everywhere (SideMask6.packedShift reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  Weight.thenShift step0 (Weight.everywhere (SideMask6.packedShift reg1 fitP0 fitM0 fitP1 fitM1 lo1 hi1 rows1))
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.thenShift step1 (Weight.everywhere (SideMask6.packedShift reg2 fitP1 fitM1 fitP2 fitM2 lo2 hi2 rows2))
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.thenShift step2 (Weight.everywhere (SideMask6.packedShift reg3 fitP2 fitM2 fitP3 fitM3 lo3 hi3 rows3))
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Weight.Shift P M R4.P R4.M :=
  Weight.thenShift step3 (Weight.everywhere (SideMask6.packedShift reg4 fitP3 fitM3 fitP4 fitM4 lo4 hi4 rows4))
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.thenShift step4 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg5 Weight.Disk3.good fitP4 fitM4 fitP5 fitM5 lo5 hi5 rows5 pos5 diskReplay)
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.everywhere (SideMask6.packedShift reg6 fitP fitM fitP6 fitM6 lo6 hi6 rows6)
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.thenShift step6 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg7 Weight.Disk3.good fitP6 fitM6 fitP7 fitM7 lo7 hi7 rows7 pos7 diskReplay)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.everywhere (SideMask6.packedShift reg8 fitP fitM fitP8 fitM8 lo8 hi8 rows8)
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.thenShift step8 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg9 Weight.Disk3.good fitP8 fitM8 fitP9 fitM9 lo9 hi9 rows9 pos9 diskReplay)
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.everywhere (SideMask6.packedShift reg10 fitP fitM fitP10 fitM10 lo10 hi10 rows10)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.thenShift step10 (Weight.everywhere (SideMask6.packedShift reg11 fitP10 fitM10 fitP11 fitM11 lo11 hi11 rows11))
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.thenShift step11 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg12 Weight.Disk3.good fitP11 fitM11 fitP12 fitM12 lo12 hi12 rows12 pos12 diskReplay)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.everywhere (SideMask6.packedShift reg13 fitP fitM fitP13 fitM13 lo13 hi13 rows13)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.everywhere (SideMask6.packedShift reg14 fitP13 fitM13 fitP14 fitM14 lo14 hi14 rows14))
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.thenShift step14 (Weight.everywhere (SideMask6.packedShift reg15 fitP14 fitM14 fitP15 fitM15 lo15 hi15 rows15))
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.thenShift step15 (Weight.everywhere (SideMask6.packedShift reg16 fitP15 fitM15 fitP16 fitM16 lo16 hi16 rows16))
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg17 Weight.Disk3.good fitP16 fitM16 fitP17 fitM17 lo17 hi17 rows17 pos17 diskReplay)
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.everywhere (SideMask6.packedShift reg18 fitP fitM fitP18 fitM18 lo18 hi18 rows18)
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.thenShift step18 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg19 Weight.Disk3.good fitP18 fitM18 fitP19 fitM19 lo19 hi19 rows19 pos19 diskReplay)
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg20 Weight.Disk3.good fitP fitM fitP20 fitM20 lo20 hi20 rows20 pos20 diskReplay)
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.everywhere (SideMask6.packedShift reg21 fitP fitM fitP21 fitM21 lo21 hi21 rows21)
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg22 Weight.Disk3.good fitP21 fitM21 fitP22 fitM22 lo22 hi22 rows22 pos22 diskReplay)
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.everywhere (SideMask6.packedShift reg23 fitP fitM fitP23 fitM23 lo23 hi23 rows23)
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.thenShift step23 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg24 Weight.Disk3.good fitP23 fitM23 fitP24 fitM24 lo24 hi24 rows24 pos24 diskReplay)
theorem fitP25 : FitsBank R25.P := foldAnd_ok boundedP25
theorem fitM25 : FitsBank R25.M := foldAnd_ok boundedM25
theorem step25 : Weight.Shift P M R25.P R25.M :=
  Weight.everywhere (SideMask6.packedShift reg25 fitP fitM fitP25 fitM25 lo25 hi25 rows25)
theorem fitP26 : FitsBank R26.P := foldAnd_ok boundedP26
theorem fitM26 : FitsBank R26.M := foldAnd_ok boundedM26
theorem step26 : Weight.Shift P M R26.P R26.M :=
  Weight.thenShift step25 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg26 Weight.Disk3.good fitP25 fitM25 fitP26 fitM26 lo26 hi26 rows26 pos26 diskReplay)
theorem fitP27 : FitsBank R27.P := foldAnd_ok boundedP27
theorem fitM27 : FitsBank R27.M := foldAnd_ok boundedM27
theorem step27 : Weight.Shift P M R27.P R27.M :=
  Weight.everywhere (SideMask6.packedShift reg27 fitP fitM fitP27 fitM27 lo27 hi27 rows27)
theorem fitP28 : FitsBank R28.P := foldAnd_ok boundedP28
theorem fitM28 : FitsBank R28.M := foldAnd_ok boundedM28
theorem step28 : Weight.Shift P M R28.P R28.M :=
  Weight.thenShift step27 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg28 Weight.Disk3.good fitP27 fitM27 fitP28 fitM28 lo28 hi28 rows28 pos28 diskReplay)
theorem fitP29 : FitsBank R29.P := foldAnd_ok boundedP29
theorem fitM29 : FitsBank R29.M := foldAnd_ok boundedM29
theorem step29 : Weight.Shift P M R29.P R29.M :=
  Weight.everywhere (SideMask6.packedShift reg29 fitP fitM fitP29 fitM29 lo29 hi29 rows29)
theorem fitP30 : FitsBank R30.P := foldAnd_ok boundedP30
theorem fitM30 : FitsBank R30.M := foldAnd_ok boundedM30
theorem step30 : Weight.Shift P M R30.P R30.M :=
  Weight.thenShift step29 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg30 Weight.Disk3.good fitP29 fitM29 fitP30 fitM30 lo30 hi30 rows30 pos30 diskReplay)
theorem fitP31 : FitsBank R31.P := foldAnd_ok boundedP31
theorem fitM31 : FitsBank R31.M := foldAnd_ok boundedM31
theorem step31 : Weight.Shift P M R31.P R31.M :=
  Weight.everywhere (SideMask6.packedShift reg31 fitP fitM fitP31 fitM31 lo31 hi31 rows31)
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Shift P M R32.P R32.M :=
  Weight.thenShift step31 (Weight.everywhere (SideMask6.packedShift reg32 fitP31 fitM31 fitP32 fitM32 lo32 hi32 rows32))
theorem fitP33 : FitsBank R33.P := foldAnd_ok boundedP33
theorem fitM33 : FitsBank R33.M := foldAnd_ok boundedM33
theorem step33 : Weight.Shift P M R33.P R33.M :=
  Weight.thenShift step32 (Weight.everywhere (SideMask6.packedShift reg33 fitP32 fitM32 fitP33 fitM33 lo33 hi33 rows33))
theorem fitP34 : FitsBank R34.P := foldAnd_ok boundedP34
theorem fitM34 : FitsBank R34.M := foldAnd_ok boundedM34
theorem step34 : Weight.Shift P M R34.P R34.M :=
  Weight.thenShift step33 (Weight.everywhere (SideMask6.packedShift reg34 fitP33 fitM33 fitP34 fitM34 lo34 hi34 rows34))
theorem fitP35 : FitsBank R35.P := foldAnd_ok boundedP35
theorem fitM35 : FitsBank R35.M := foldAnd_ok boundedM35
theorem step35 : Weight.Shift P M R35.P R35.M :=
  Weight.thenShift step34 (Weight.everywhere (SideMask6.packedShift reg35 fitP34 fitM34 fitP35 fitM35 lo35 hi35 rows35))
theorem fitP36 : FitsBank R36.P := foldAnd_ok boundedP36
theorem fitM36 : FitsBank R36.M := foldAnd_ok boundedM36
theorem step36 : Weight.Shift P M R36.P R36.M :=
  Weight.thenShift step35 (Weight.everywhere (SideMask6.packedShift reg36 fitP35 fitM35 fitP36 fitM36 lo36 hi36 rows36))
theorem fitP37 : FitsBank R37.P := foldAnd_ok boundedP37
theorem fitM37 : FitsBank R37.M := foldAnd_ok boundedM37
theorem step37 : Weight.Shift P M R37.P R37.M :=
  Weight.thenShift step36 (Weight.Disk3.from_stencil (valid_pick 30) exact_angles reg37 Weight.Disk3.good fitP36 fitM36 fitP37 fitM37 lo37 hi37 rows37 pos37 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R5.P,R5.M,step5, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP5 fitM5 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R5.P,R5.M,step5, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP5 fitM5 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R7.P,R7.M,step7, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP7 fitM7 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R9.P,R9.M,step9, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP9 fitM9 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R12.P,R12.M,step12, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP12 fitM12 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R17.P,R17.M,step17, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP17 fitM17 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R19.P,R19.M,step19, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP19 fitM19 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R20.P,R20.M,step20, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP20 fitM20 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R22.P,R22.M,step22, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP22 fitM22 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R24.P,R24.M,step24, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP24 fitM24 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R26.P,R26.M,step26, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP26 fitM26 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R26.P,R26.M,step26, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP26 fitM26 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R28.P,R28.M,step28, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP28 fitM28 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R20.P,R20.M,step20, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP20 fitM20 13) row13 scalar7 hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R30.P,R30.M,step30, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP30 fitM30 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R37.P,R37.M,step37, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP37 fitM37 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 30) (Horizon.H 16106128) P M (Q (pick 30) Broad30.source) :=
  Horizon.check_price (by decide : 0 < 16106128) (valid_pick 30) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (12/25) 30 :=
  sideOnDisk (n:=30) (j:=16106128) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.M30
#print axioms Thomson.PackedShell.M30.pair_bound







namespace Thomson.PackedShell.M35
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
  Weight.everywhere (SideMask6.packedShift reg0 fitP fitM fitP0 fitM0 lo0 hi0 rows0)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  Weight.everywhere (SideMask6.packedShift reg1 fitP fitM fitP1 fitM1 lo1 hi1 rows1)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.thenShift step1 (Weight.everywhere (SideMask6.packedShift reg2 fitP1 fitM1 fitP2 fitM2 lo2 hi2 rows2))
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.thenShift step2 (Weight.everywhere (SideMask6.packedShift reg3 fitP2 fitM2 fitP3 fitM3 lo3 hi3 rows3))
theorem fitP4 : FitsBank R4.P := foldAnd_ok boundedP4
theorem fitM4 : FitsBank R4.M := foldAnd_ok boundedM4
theorem step4 : Weight.Shift P M R4.P R4.M :=
  Weight.thenShift step3 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg4 Weight.Disk3.good fitP3 fitM3 fitP4 fitM4 lo4 hi4 rows4 pos4 diskReplay)
theorem fitP5 : FitsBank R5.P := foldAnd_ok boundedP5
theorem fitM5 : FitsBank R5.M := foldAnd_ok boundedM5
theorem step5 : Weight.Shift P M R5.P R5.M :=
  Weight.everywhere (SideMask6.packedShift reg5 fitP fitM fitP5 fitM5 lo5 hi5 rows5)
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.thenShift step5 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg6 Weight.Disk3.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 diskReplay)
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.everywhere (SideMask6.packedShift reg7 fitP fitM fitP7 fitM7 lo7 hi7 rows7)
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.thenShift step7 (Weight.everywhere (SideMask6.packedShift reg8 fitP7 fitM7 fitP8 fitM8 lo8 hi8 rows8))
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Shift P M R9.P R9.M :=
  Weight.thenShift step8 (Weight.everywhere (SideMask6.packedShift reg9 fitP8 fitM8 fitP9 fitM9 lo9 hi9 rows9))
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.thenShift step9 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg10 Weight.Disk3.good fitP9 fitM9 fitP10 fitM10 lo10 hi10 rows10 pos10 diskReplay)
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.everywhere (SideMask6.packedShift reg11 fitP fitM fitP11 fitM11 lo11 hi11 rows11)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.thenShift step11 (Weight.everywhere (SideMask6.packedShift reg12 fitP11 fitM11 fitP12 fitM12 lo12 hi12 rows12))
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.thenShift step12 (Weight.everywhere (SideMask6.packedShift reg13 fitP12 fitM12 fitP13 fitM13 lo13 hi13 rows13))
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg14 Weight.Disk3.good fitP13 fitM13 fitP14 fitM14 lo14 hi14 rows14 pos14 diskReplay)
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.everywhere (SideMask6.packedShift reg15 fitP fitM fitP15 fitM15 lo15 hi15 rows15)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.thenShift step15 (Weight.everywhere (SideMask6.packedShift reg16 fitP15 fitM15 fitP16 fitM16 lo16 hi16 rows16))
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.everywhere (SideMask6.packedShift reg17 fitP16 fitM16 fitP17 fitM17 lo17 hi17 rows17))
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.thenShift step17 (Weight.everywhere (SideMask6.packedShift reg18 fitP17 fitM17 fitP18 fitM18 lo18 hi18 rows18))
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.thenShift step18 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg19 Weight.Disk3.good fitP18 fitM18 fitP19 fitM19 lo19 hi19 rows19 pos19 diskReplay)
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  Weight.everywhere (SideMask6.packedShift reg20 fitP fitM fitP20 fitM20 lo20 hi20 rows20)
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.thenShift step20 (Weight.everywhere (SideMask6.packedShift reg21 fitP20 fitM20 fitP21 fitM21 lo21 hi21 rows21))
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg22 Weight.Disk3.good fitP21 fitM21 fitP22 fitM22 lo22 hi22 rows22 pos22 diskReplay)
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.everywhere (SideMask6.packedShift reg23 fitP fitM fitP23 fitM23 lo23 hi23 rows23)
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.thenShift step23 (Weight.everywhere (SideMask6.packedShift reg24 fitP23 fitM23 fitP24 fitM24 lo24 hi24 rows24))
theorem fitP25 : FitsBank R25.P := foldAnd_ok boundedP25
theorem fitM25 : FitsBank R25.M := foldAnd_ok boundedM25
theorem step25 : Weight.Shift P M R25.P R25.M :=
  Weight.thenShift step24 (Weight.everywhere (SideMask6.packedShift reg25 fitP24 fitM24 fitP25 fitM25 lo25 hi25 rows25))
theorem fitP26 : FitsBank R26.P := foldAnd_ok boundedP26
theorem fitM26 : FitsBank R26.M := foldAnd_ok boundedM26
theorem step26 : Weight.Shift P M R26.P R26.M :=
  Weight.thenShift step25 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg26 Weight.Disk3.good fitP25 fitM25 fitP26 fitM26 lo26 hi26 rows26 pos26 diskReplay)
theorem fitP27 : FitsBank R27.P := foldAnd_ok boundedP27
theorem fitM27 : FitsBank R27.M := foldAnd_ok boundedM27
theorem step27 : Weight.Shift P M R27.P R27.M :=
  Weight.everywhere (SideMask6.packedShift reg27 fitP fitM fitP27 fitM27 lo27 hi27 rows27)
theorem fitP28 : FitsBank R28.P := foldAnd_ok boundedP28
theorem fitM28 : FitsBank R28.M := foldAnd_ok boundedM28
theorem step28 : Weight.Shift P M R28.P R28.M :=
  Weight.thenShift step27 (Weight.everywhere (SideMask6.packedShift reg28 fitP27 fitM27 fitP28 fitM28 lo28 hi28 rows28))
theorem fitP29 : FitsBank R29.P := foldAnd_ok boundedP29
theorem fitM29 : FitsBank R29.M := foldAnd_ok boundedM29
theorem step29 : Weight.Shift P M R29.P R29.M :=
  Weight.everywhere (SideMask6.packedShift reg29 fitP fitM fitP29 fitM29 lo29 hi29 rows29)
theorem fitP30 : FitsBank R30.P := foldAnd_ok boundedP30
theorem fitM30 : FitsBank R30.M := foldAnd_ok boundedM30
theorem step30 : Weight.Shift P M R30.P R30.M :=
  Weight.thenShift step29 (Weight.everywhere (SideMask6.packedShift reg30 fitP29 fitM29 fitP30 fitM30 lo30 hi30 rows30))
theorem fitP31 : FitsBank R31.P := foldAnd_ok boundedP31
theorem fitM31 : FitsBank R31.M := foldAnd_ok boundedM31
theorem step31 : Weight.Shift P M R31.P R31.M :=
  Weight.thenShift step30 (Weight.everywhere (SideMask6.packedShift reg31 fitP30 fitM30 fitP31 fitM31 lo31 hi31 rows31))
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Shift P M R32.P R32.M :=
  Weight.thenShift step31 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg32 Weight.Disk3.good fitP31 fitM31 fitP32 fitM32 lo32 hi32 rows32 pos32 diskReplay)
theorem fitP33 : FitsBank R33.P := foldAnd_ok boundedP33
theorem fitM33 : FitsBank R33.M := foldAnd_ok boundedM33
theorem step33 : Weight.Shift P M R33.P R33.M :=
  Weight.everywhere (SideMask6.packedShift reg33 fitP fitM fitP33 fitM33 lo33 hi33 rows33)
theorem fitP34 : FitsBank R34.P := foldAnd_ok boundedP34
theorem fitM34 : FitsBank R34.M := foldAnd_ok boundedM34
theorem step34 : Weight.Shift P M R34.P R34.M :=
  Weight.thenShift step33 (Weight.everywhere (SideMask6.packedShift reg34 fitP33 fitM33 fitP34 fitM34 lo34 hi34 rows34))
theorem fitP35 : FitsBank R35.P := foldAnd_ok boundedP35
theorem fitM35 : FitsBank R35.M := foldAnd_ok boundedM35
theorem step35 : Weight.Shift P M R35.P R35.M :=
  Weight.thenShift step34 (Weight.everywhere (SideMask6.packedShift reg35 fitP34 fitM34 fitP35 fitM35 lo35 hi35 rows35))
theorem fitP36 : FitsBank R36.P := foldAnd_ok boundedP36
theorem fitM36 : FitsBank R36.M := foldAnd_ok boundedM36
theorem step36 : Weight.Shift P M R36.P R36.M :=
  Weight.thenShift step35 (Weight.everywhere (SideMask6.packedShift reg36 fitP35 fitM35 fitP36 fitM36 lo36 hi36 rows36))
theorem fitP37 : FitsBank R37.P := foldAnd_ok boundedP37
theorem fitM37 : FitsBank R37.M := foldAnd_ok boundedM37
theorem step37 : Weight.Shift P M R37.P R37.M :=
  Weight.thenShift step36 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg37 Weight.Disk3.good fitP36 fitM36 fitP37 fitM37 lo37 hi37 rows37 pos37 diskReplay)
theorem fitP38 : FitsBank R38.P := foldAnd_ok boundedP38
theorem fitM38 : FitsBank R38.M := foldAnd_ok boundedM38
theorem step38 : Weight.Shift P M R38.P R38.M :=
  Weight.everywhere (SideMask6.packedShift reg38 fitP fitM fitP38 fitM38 lo38 hi38 rows38)
theorem fitP39 : FitsBank R39.P := foldAnd_ok boundedP39
theorem fitM39 : FitsBank R39.M := foldAnd_ok boundedM39
theorem step39 : Weight.Shift P M R39.P R39.M :=
  Weight.thenShift step38 (Weight.everywhere (SideMask6.packedShift reg39 fitP38 fitM38 fitP39 fitM39 lo39 hi39 rows39))
theorem fitP40 : FitsBank R40.P := foldAnd_ok boundedP40
theorem fitM40 : FitsBank R40.M := foldAnd_ok boundedM40
theorem step40 : Weight.Shift P M R40.P R40.M :=
  Weight.thenShift step39 (Weight.everywhere (SideMask6.packedShift reg40 fitP39 fitM39 fitP40 fitM40 lo40 hi40 rows40))
theorem fitP41 : FitsBank R41.P := foldAnd_ok boundedP41
theorem fitM41 : FitsBank R41.M := foldAnd_ok boundedM41
theorem step41 : Weight.Shift P M R41.P R41.M :=
  Weight.thenShift step40 (Weight.everywhere (SideMask6.packedShift reg41 fitP40 fitM40 fitP41 fitM41 lo41 hi41 rows41))
theorem fitP42 : FitsBank R42.P := foldAnd_ok boundedP42
theorem fitM42 : FitsBank R42.M := foldAnd_ok boundedM42
theorem step42 : Weight.Shift P M R42.P R42.M :=
  Weight.thenShift step41 (Weight.Disk3.from_stencil (valid_pick 35) exact_angles reg42 Weight.Disk3.good fitP41 fitM41 fitP42 fitM42 lo42 hi42 rows42 pos42 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R4.P,R4.M,step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP6 fitM6 2) (by decide +kernel) (foldAnd_ok row2) hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP10 fitM10 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R14.P,R14.M,step14, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP14 fitM14 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R0.P,R0.M,step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R19.P,R19.M,step19, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP19 fitM19 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R22.P,R22.M,step22, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP22 fitM22 8) (by decide +kernel) (foldAnd_ok row8) hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R26.P,R26.M,step26, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP26 fitM26 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R28.P,R28.M,step28, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP28 fitM28 10) (by decide +kernel) (foldAnd_ok row10) hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R32.P,R32.M,step32, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP32 fitM32 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R37.P,R37.M,step37, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP37 fitM37 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R22.P,R22.M,step22, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP22 fitM22 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R42.P,R42.M,step42, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP42 fitM42 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R28.P,R28.M,step28, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP28 fitM28 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 35) (Horizon.H 16106128) P M (Q (pick 35) Broad35.source) :=
  Horizon.check_price (by decide : 0 < 16106128) (valid_pick 35) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (12/25) 35 :=
  sideOnDisk (n:=35) (j:=16106128) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.M35
#print axioms Thomson.PackedShell.M35.pair_bound
