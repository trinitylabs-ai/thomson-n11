import SideLateDisk
import SideMaskDelta
import SideElCheck03
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLS03Rows
import ShellPhysicalKLS03Checks








namespace Thomson.PackedShell.S03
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
  (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg0 Weight.Disk3.good fitP fitM fitP0 fitM0 lo0 hi0 rows0 pos0 diskReplay)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  Weight.everywhere (SideMask6.singleSquare reg1 fitP fitM fitP1 fitM1 pair1 rows1)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.thenShift step1 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg2 Weight.Disk3.good fitP1 fitM1 fitP2 fitM2 lo2 hi2 rows2 pos2 diskReplay)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.everywhere (SideMask6.singleSquare reg3 fitP fitM fitP3 fitM3 pair3 rows3)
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
theorem step6 : Weight.Regional.Shift Weight.E03.domain P M R6.P R6.M :=
  Weight.Regional.attach step5 (Weight.Regional.from_stencil (valid_pick 3) exact_angles reg6 Weight.E03.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 ellReplay (Weight.E03.nonneg _))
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
  Weight.thenShift step8 (Weight.everywhere (SideMask6.singleSquare reg9 fitP8 fitM8 fitP9 fitM9 pair9 rows9))
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Shift P M R10.P R10.M :=
  Weight.thenShift step9 (Weight.everywhere (SideMask6.singleSquare reg10 fitP9 fitM9 fitP10 fitM10 pair10 rows10))
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.thenShift step10 (Weight.everywhere (SideMask6.singleSquare reg11 fitP10 fitM10 fitP11 fitM11 pair11 rows11))
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.thenShift step11 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg12 Weight.Disk3.good fitP11 fitM11 fitP12 fitM12 lo12 hi12 rows12 pos12 diskReplay)
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.everywhere (SideMask6.singleSquare reg13 fitP fitM fitP13 fitM13 pair13 rows13)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg14 Weight.Disk3.good fitP13 fitM13 fitP14 fitM14 lo14 hi14 rows14 pos14 diskReplay)
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.everywhere (SideMask6.singleSquare reg15 fitP fitM fitP15 fitM15 pair15 rows15)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Regional.Shift Weight.E03.domain P M R16.P R16.M :=
  Weight.Regional.attach step15 (Weight.Regional.from_stencil (valid_pick 3) exact_angles reg16 Weight.E03.good fitP15 fitM15 fitP16 fitM16 lo16 hi16 rows16 pos16 ellReplay (Weight.E03.nonneg _))
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.everywhere (SideMask6.singleSquare reg17 fitP fitM fitP17 fitM17 pair17 rows17)
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.thenShift step17 (Weight.everywhere (SideMask6.singleSquare reg18 fitP17 fitM17 fitP18 fitM18 pair18 rows18))
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.thenShift step18 (Weight.everywhere (SideMask6.singleSquare reg19 fitP18 fitM18 fitP19 fitM19 pair19 rows19))
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  Weight.thenShift step19 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg20 Weight.Disk3.good fitP19 fitM19 fitP20 fitM20 lo20 hi20 rows20 pos20 diskReplay)
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.everywhere (SideMask6.singleSquare reg21 fitP fitM fitP21 fitM21 pair21 rows21)
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.everywhere (SideMask6.singleSquare reg22 fitP21 fitM21 fitP22 fitM22 pair22 rows22))
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.thenShift step22 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg23 Weight.Disk3.good fitP22 fitM22 fitP23 fitM23 lo23 hi23 rows23 pos23 diskReplay)
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.everywhere (SideMask6.singleSquare reg24 fitP fitM fitP24 fitM24 pair24 rows24)
theorem fitP25 : FitsBank R25.P := foldAnd_ok boundedP25
theorem fitM25 : FitsBank R25.M := foldAnd_ok boundedM25
theorem step25 : Weight.Shift P M R25.P R25.M :=
  Weight.thenShift step24 (Weight.everywhere (SideMask6.singleSquare reg25 fitP24 fitM24 fitP25 fitM25 pair25 rows25))
theorem fitP26 : FitsBank R26.P := foldAnd_ok boundedP26
theorem fitM26 : FitsBank R26.M := foldAnd_ok boundedM26
theorem step26 : Weight.Shift P M R26.P R26.M :=
  Weight.thenShift step25 (Weight.everywhere (SideMask6.singleSquare reg26 fitP25 fitM25 fitP26 fitM26 pair26 rows26))
theorem fitP27 : FitsBank R27.P := foldAnd_ok boundedP27
theorem fitM27 : FitsBank R27.M := foldAnd_ok boundedM27
theorem step27 : Weight.Regional.Shift Weight.E03.domain P M R27.P R27.M :=
  Weight.Regional.attach step26 (Weight.Regional.from_stencil (valid_pick 3) exact_angles reg27 Weight.E03.good fitP26 fitM26 fitP27 fitM27 lo27 hi27 rows27 pos27 ellReplay (Weight.E03.nonneg _))
theorem fitP28 : FitsBank R28.P := foldAnd_ok boundedP28
theorem fitM28 : FitsBank R28.M := foldAnd_ok boundedM28
theorem step28 : Weight.Shift P M R28.P R28.M :=
  Weight.everywhere (SideMask6.singleSquare reg28 fitP fitM fitP28 fitM28 pair28 rows28)
theorem fitP29 : FitsBank R29.P := foldAnd_ok boundedP29
theorem fitM29 : FitsBank R29.M := foldAnd_ok boundedM29
theorem step29 : Weight.Shift P M R29.P R29.M :=
  Weight.thenShift step28 (Weight.everywhere (SideMask6.singleSquare reg29 fitP28 fitM28 fitP29 fitM29 pair29 rows29))
theorem fitP30 : FitsBank R30.P := foldAnd_ok boundedP30
theorem fitM30 : FitsBank R30.M := foldAnd_ok boundedM30
theorem step30 : Weight.Shift P M R30.P R30.M :=
  Weight.thenShift step29 (Weight.everywhere (SideMask6.singleSquare reg30 fitP29 fitM29 fitP30 fitM30 pair30 rows30))
theorem fitP31 : FitsBank R31.P := foldAnd_ok boundedP31
theorem fitM31 : FitsBank R31.M := foldAnd_ok boundedM31
theorem step31 : Weight.Shift P M R31.P R31.M :=
  Weight.thenShift step30 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg31 Weight.Disk3.good fitP30 fitM30 fitP31 fitM31 lo31 hi31 rows31 pos31 diskReplay)
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Shift P M R32.P R32.M :=
  Weight.everywhere (SideMask6.singleSquare reg32 fitP fitM fitP32 fitM32 pair32 rows32)
theorem fitP33 : FitsBank R33.P := foldAnd_ok boundedP33
theorem fitM33 : FitsBank R33.M := foldAnd_ok boundedM33
theorem step33 : Weight.Shift P M R33.P R33.M :=
  Weight.thenShift step32 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg33 Weight.Disk3.good fitP32 fitM32 fitP33 fitM33 lo33 hi33 rows33 pos33 diskReplay)
theorem fitP34 : FitsBank R34.P := foldAnd_ok boundedP34
theorem fitM34 : FitsBank R34.M := foldAnd_ok boundedM34
theorem step34 : Weight.Shift P M R34.P R34.M :=
  Weight.everywhere (SideMask6.singleSquare reg34 fitP fitM fitP34 fitM34 pair34 rows34)
theorem fitP35 : FitsBank R35.P := foldAnd_ok boundedP35
theorem fitM35 : FitsBank R35.M := foldAnd_ok boundedM35
theorem step35 : Weight.Shift P M R35.P R35.M :=
  Weight.thenShift step34 (Weight.everywhere (SideMask6.singleSquare reg35 fitP34 fitM34 fitP35 fitM35 pair35 rows35))
theorem fitP36 : FitsBank R36.P := foldAnd_ok boundedP36
theorem fitM36 : FitsBank R36.M := foldAnd_ok boundedM36
theorem step36 : Weight.Shift P M R36.P R36.M :=
  Weight.thenShift step35 (Weight.everywhere (SideMask6.singleSquare reg36 fitP35 fitM35 fitP36 fitM36 pair36 rows36))
theorem fitP37 : FitsBank R37.P := foldAnd_ok boundedP37
theorem fitM37 : FitsBank R37.M := foldAnd_ok boundedM37
theorem step37 : Weight.Shift P M R37.P R37.M :=
  Weight.thenShift step36 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg37 Weight.Disk3.good fitP36 fitM36 fitP37 fitM37 lo37 hi37 rows37 pos37 diskReplay)
theorem fitP38 : FitsBank R38.P := foldAnd_ok boundedP38
theorem fitM38 : FitsBank R38.M := foldAnd_ok boundedM38
theorem step38 : Weight.Shift P M R38.P R38.M :=
  Weight.everywhere (SideMask6.singleSquare reg38 fitP fitM fitP38 fitM38 pair38 rows38)
theorem fitP39 : FitsBank R39.P := foldAnd_ok boundedP39
theorem fitM39 : FitsBank R39.M := foldAnd_ok boundedM39
theorem step39 : Weight.Shift P M R39.P R39.M :=
  Weight.thenShift step38 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg39 Weight.Disk3.good fitP38 fitM38 fitP39 fitM39 lo39 hi39 rows39 pos39 diskReplay)
theorem fitP40 : FitsBank R40.P := foldAnd_ok boundedP40
theorem fitM40 : FitsBank R40.M := foldAnd_ok boundedM40
theorem step40 : Weight.Shift P M R40.P R40.M :=
  Weight.everywhere (SideMask6.singleSquare reg40 fitP fitM fitP40 fitM40 pair40 rows40)
theorem fitP41 : FitsBank R41.P := foldAnd_ok boundedP41
theorem fitM41 : FitsBank R41.M := foldAnd_ok boundedM41
theorem step41 : Weight.Shift P M R41.P R41.M :=
  Weight.thenShift step40 (Weight.Disk3.from_stencil (valid_pick 3) exact_angles reg41 Weight.Disk3.good fitP40 fitM40 fitP41 fitM41 lo41 hi41 rows41 pos41 diskReplay)
theorem fitP42 : FitsBank R42.P := foldAnd_ok boundedP42
theorem fitM42 : FitsBank R42.M := foldAnd_ok boundedM42
theorem step42 : Weight.Shift P M R42.P R42.M :=
  Weight.everywhere (SideMask6.singleSquare reg42 fitP fitM fitP42 fitM42 pair42 rows42)
theorem fitP43 : FitsBank R43.P := foldAnd_ok boundedP43
theorem fitM43 : FitsBank R43.M := foldAnd_ok boundedM43
theorem step43 : Weight.Shift P M R43.P R43.M :=
  Weight.thenShift step42 (Weight.everywhere (SideMask6.singleSquare reg43 fitP42 fitM42 fitP43 fitM43 pair43 rows43))
theorem fitP44 : FitsBank R44.P := foldAnd_ok boundedP44
theorem fitM44 : FitsBank R44.M := foldAnd_ok boundedM44
theorem step44 : Weight.Shift P M R44.P R44.M :=
  Weight.thenShift step43 (Weight.everywhere (SideMask6.singleSquare reg44 fitP43 fitM43 fitP44 fitM44 pair44 rows44))
theorem fitP45 : FitsBank R45.P := foldAnd_ok boundedP45
theorem fitM45 : FitsBank R45.M := foldAnd_ok boundedM45
theorem step45 : Weight.Regional.Shift Weight.E03.domain P M R45.P R45.M :=
  Weight.Regional.attach step44 (Weight.Regional.from_stencil (valid_pick 3) exact_angles reg45 Weight.E03.good fitP44 fitM44 fitP45 fitM45 lo45 hi45 rows45 pos45 ellReplay (Weight.E03.nonneg _))
theorem dir0 : Weight.Regional.Sign Weight.E03.domain P M 0 guard :=
  ⟨R0.P,R0.M,Weight.Regional.lift step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 0) row0 scalar0 hx hy hz ht⟩
theorem dir1 : Weight.Regional.Sign Weight.E03.domain P M 1 guard :=
  ⟨R2.P,R2.M,Weight.Regional.lift step2, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP2 fitM2 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Regional.Sign Weight.E03.domain P M 2 guard :=
  ⟨R6.P,R6.M,step6, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP6 fitM6 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Regional.Sign Weight.E03.domain P M 3 guard :=
  ⟨R12.P,R12.M,Weight.Regional.lift step12, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP12 fitM12 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Regional.Sign Weight.E03.domain P M 4 guard :=
  ⟨R14.P,R14.M,Weight.Regional.lift step14, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP14 fitM14 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Regional.Sign Weight.E03.domain P M 5 guard :=
  ⟨R16.P,R16.M,step16, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP16 fitM16 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Regional.Sign Weight.E03.domain P M 6 guard :=
  ⟨R20.P,R20.M,Weight.Regional.lift step20, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP20 fitM20 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Regional.Sign Weight.E03.domain P M 7 guard :=
  ⟨R23.P,R23.M,Weight.Regional.lift step23, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP23 fitM23 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Regional.Sign Weight.E03.domain P M 8 guard :=
  ⟨R27.P,R27.M,step27, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP27 fitM27 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Regional.Sign Weight.E03.domain P M 9 guard :=
  ⟨R31.P,R31.M,Weight.Regional.lift step31, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP31 fitM31 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Regional.Sign Weight.E03.domain P M 10 guard :=
  ⟨R0.P,R0.M,Weight.Regional.lift step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 10) row10 scalar0 hx hy hz ht⟩
theorem dir11 : Weight.Regional.Sign Weight.E03.domain P M 11 guard :=
  ⟨R33.P,R33.M,Weight.Regional.lift step33, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP33 fitM33 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Regional.Sign Weight.E03.domain P M 12 guard :=
  ⟨R37.P,R37.M,Weight.Regional.lift step37, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP37 fitM37 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Regional.Sign Weight.E03.domain P M 13 guard :=
  ⟨R39.P,R39.M,Weight.Regional.lift step39, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP39 fitM39 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Regional.Sign Weight.E03.domain P M 14 guard :=
  ⟨R41.P,R41.M,Weight.Regional.lift step41, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP41 fitM41 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Regional.Sign Weight.E03.domain P M 15 guard :=
  ⟨R45.P,R45.M,step45, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP45 fitM45 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Regional.Sign Weight.E03.domain P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 3) (Horizon.H 24830280) P M (Q (pick 3) Broad03.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 3) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (37/50) 3 :=
  sideOnGuard (F:=Weight.E03.domain) (n:=3) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price (fun r v _ _ _ _ hh => EllMetric.divided (valid_pick 3) Weight.E03.compared _ (by unfold Horizon.H; positivity) hh) all_signs
end
end Thomson.PackedShell.S03
#print axioms Thomson.PackedShell.S03.pair_bound
