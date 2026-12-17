import SideLateDisk
import SideMaskDelta
import SideJetCap
import SideElCheck52
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLS52Rows
import ShellPhysicalKLS52Checks









namespace Thomson.PackedShell.S52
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
  Weight.thenShift step2 (Weight.everywhere (SideMask6.singleSquare reg3 fitP2 fitM2 fitP3 fitM3 pair3 rows3))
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
  Weight.thenShift step5 (Weight.everywhere (SideMask6.singleSquare reg6 fitP5 fitM5 fitP6 fitM6 pair6 rows6))
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Shift P M R7.P R7.M :=
  Weight.thenShift step6 (Weight.everywhere (SideMask6.singleSquare reg7 fitP6 fitM6 fitP7 fitM7 pair7 rows7))
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.thenShift step7 (Weight.everywhere (SideMask6.singleSquare reg8 fitP7 fitM7 fitP8 fitM8 pair8 rows8))
theorem fitP9 : FitsBank R9.P := foldAnd_ok boundedP9
theorem fitM9 : FitsBank R9.M := foldAnd_ok boundedM9
theorem step9 : Weight.Regional.Shift (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M R9.P R9.M :=
  Weight.Regional.attach step8 (Weight.Regional.from_stencil (valid_pick 52) exact_angles reg9 Weight.E52.good fitP8 fitM8 fitP9 fitM9 lo9 hi9 rows9 pos9 ellReplay (fun z hz => Weight.E52.nonneg _ z hz.1))
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Regional.Shift (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M R10.P R10.M :=
  Weight.Regional.compose step9 (Weight.Regional.from_stencil (valid_pick 52) exact_angles reg10 Weight.E52.cash fitP9 fitM9 fitP10 fitM10 lo10 hi10 rows10 pos10 capReplay (Stencil.Tilt.nonneg _ (by decide : 0 < (24830280:ℕ))))
theorem fitP11 : FitsBank R11.P := foldAnd_ok boundedP11
theorem fitM11 : FitsBank R11.M := foldAnd_ok boundedM11
theorem step11 : Weight.Shift P M R11.P R11.M :=
  Weight.everywhere (SideMask6.singleSquare reg11 fitP fitM fitP11 fitM11 pair11 rows11)
theorem fitP12 : FitsBank R12.P := foldAnd_ok boundedP12
theorem fitM12 : FitsBank R12.M := foldAnd_ok boundedM12
theorem step12 : Weight.Shift P M R12.P R12.M :=
  Weight.thenShift step11 (Weight.everywhere (SideMask6.singleSquare reg12 fitP11 fitM11 fitP12 fitM12 pair12 rows12))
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
  Weight.thenShift step14 (Weight.everywhere (SideMask6.singleSquare reg15 fitP14 fitM14 fitP15 fitM15 pair15 rows15))
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.thenShift step15 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg16 Weight.Disk3.good fitP15 fitM15 fitP16 fitM16 lo16 hi16 rows16 pos16 diskReplay)
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.everywhere (SideMask6.singleSquare reg17 fitP fitM fitP17 fitM17 pair17 rows17)
theorem fitP18 : FitsBank R18.P := foldAnd_ok boundedP18
theorem fitM18 : FitsBank R18.M := foldAnd_ok boundedM18
theorem step18 : Weight.Shift P M R18.P R18.M :=
  Weight.thenShift step17 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg18 Weight.Disk3.good fitP17 fitM17 fitP18 fitM18 lo18 hi18 rows18 pos18 diskReplay)
theorem fitP19 : FitsBank R19.P := foldAnd_ok boundedP19
theorem fitM19 : FitsBank R19.M := foldAnd_ok boundedM19
theorem step19 : Weight.Shift P M R19.P R19.M :=
  Weight.everywhere (SideMask6.singleSquare reg19 fitP fitM fitP19 fitM19 pair19 rows19)
theorem fitP20 : FitsBank R20.P := foldAnd_ok boundedP20
theorem fitM20 : FitsBank R20.M := foldAnd_ok boundedM20
theorem step20 : Weight.Shift P M R20.P R20.M :=
  Weight.thenShift step19 (Weight.everywhere (SideMask6.singleSquare reg20 fitP19 fitM19 fitP20 fitM20 pair20 rows20))
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.thenShift step20 (Weight.everywhere (SideMask6.singleSquare reg21 fitP20 fitM20 fitP21 fitM21 pair21 rows21))
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg22 Weight.Disk3.good fitP21 fitM21 fitP22 fitM22 lo22 hi22 rows22 pos22 diskReplay)
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.everywhere (SideMask6.singleSquare reg23 fitP fitM fitP23 fitM23 pair23 rows23)
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.thenShift step23 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg24 Weight.Disk3.good fitP23 fitM23 fitP24 fitM24 lo24 hi24 rows24 pos24 diskReplay)
theorem fitP25 : FitsBank R25.P := foldAnd_ok boundedP25
theorem fitM25 : FitsBank R25.M := foldAnd_ok boundedM25
theorem step25 : Weight.Shift P M R25.P R25.M :=
  Weight.everywhere (SideMask6.singleSquare reg25 fitP fitM fitP25 fitM25 pair25 rows25)
theorem fitP26 : FitsBank R26.P := foldAnd_ok boundedP26
theorem fitM26 : FitsBank R26.M := foldAnd_ok boundedM26
theorem step26 : Weight.Shift P M R26.P R26.M :=
  Weight.thenShift step25 (Weight.everywhere (SideMask6.singleSquare reg26 fitP25 fitM25 fitP26 fitM26 pair26 rows26))
theorem fitP27 : FitsBank R27.P := foldAnd_ok boundedP27
theorem fitM27 : FitsBank R27.M := foldAnd_ok boundedM27
theorem step27 : Weight.Shift P M R27.P R27.M :=
  Weight.thenShift step26 (Weight.everywhere (SideMask6.singleSquare reg27 fitP26 fitM26 fitP27 fitM27 pair27 rows27))
theorem fitP28 : FitsBank R28.P := foldAnd_ok boundedP28
theorem fitM28 : FitsBank R28.M := foldAnd_ok boundedM28
theorem step28 : Weight.Shift P M R28.P R28.M :=
  Weight.thenShift step27 (Weight.everywhere (SideMask6.singleSquare reg28 fitP27 fitM27 fitP28 fitM28 pair28 rows28))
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
theorem step31 : Weight.Regional.Shift (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M R31.P R31.M :=
  Weight.Regional.attach step30 (Weight.Regional.from_stencil (valid_pick 52) exact_angles reg31 Weight.E52.good fitP30 fitM30 fitP31 fitM31 lo31 hi31 rows31 pos31 ellReplay (fun z hz => Weight.E52.nonneg _ z hz.1))
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Regional.Shift (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M R32.P R32.M :=
  Weight.Regional.compose step31 (Weight.Regional.from_stencil (valid_pick 52) exact_angles reg32 Weight.E52.cash fitP31 fitM31 fitP32 fitM32 lo32 hi32 rows32 pos32 capReplay (Stencil.Tilt.nonneg _ (by decide : 0 < (24830280:ℕ))))
theorem fitP33 : FitsBank R33.P := foldAnd_ok boundedP33
theorem fitM33 : FitsBank R33.M := foldAnd_ok boundedM33
theorem step33 : Weight.Shift P M R33.P R33.M :=
  Weight.everywhere (SideMask6.singleSquare reg33 fitP fitM fitP33 fitM33 pair33 rows33)
theorem fitP34 : FitsBank R34.P := foldAnd_ok boundedP34
theorem fitM34 : FitsBank R34.M := foldAnd_ok boundedM34
theorem step34 : Weight.Shift P M R34.P R34.M :=
  Weight.thenShift step33 (Weight.everywhere (SideMask6.singleSquare reg34 fitP33 fitM33 fitP34 fitM34 pair34 rows34))
theorem fitP35 : FitsBank R35.P := foldAnd_ok boundedP35
theorem fitM35 : FitsBank R35.M := foldAnd_ok boundedM35
theorem step35 : Weight.Shift P M R35.P R35.M :=
  Weight.thenShift step34 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg35 Weight.Disk3.good fitP34 fitM34 fitP35 fitM35 lo35 hi35 rows35 pos35 diskReplay)
theorem fitP36 : FitsBank R36.P := foldAnd_ok boundedP36
theorem fitM36 : FitsBank R36.M := foldAnd_ok boundedM36
theorem step36 : Weight.Shift P M R36.P R36.M :=
  Weight.everywhere (SideMask6.singleSquare reg36 fitP fitM fitP36 fitM36 pair36 rows36)
theorem fitP37 : FitsBank R37.P := foldAnd_ok boundedP37
theorem fitM37 : FitsBank R37.M := foldAnd_ok boundedM37
theorem step37 : Weight.Shift P M R37.P R37.M :=
  Weight.thenShift step36 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg37 Weight.Disk3.good fitP36 fitM36 fitP37 fitM37 lo37 hi37 rows37 pos37 diskReplay)
theorem fitP38 : FitsBank R38.P := foldAnd_ok boundedP38
theorem fitM38 : FitsBank R38.M := foldAnd_ok boundedM38
theorem step38 : Weight.Shift P M R38.P R38.M :=
  Weight.everywhere (SideMask6.singleSquare reg38 fitP fitM fitP38 fitM38 pair38 rows38)
theorem fitP39 : FitsBank R39.P := foldAnd_ok boundedP39
theorem fitM39 : FitsBank R39.M := foldAnd_ok boundedM39
theorem step39 : Weight.Shift P M R39.P R39.M :=
  Weight.thenShift step38 (Weight.everywhere (SideMask6.singleSquare reg39 fitP38 fitM38 fitP39 fitM39 pair39 rows39))
theorem fitP40 : FitsBank R40.P := foldAnd_ok boundedP40
theorem fitM40 : FitsBank R40.M := foldAnd_ok boundedM40
theorem step40 : Weight.Shift P M R40.P R40.M :=
  Weight.thenShift step39 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg40 Weight.Disk3.good fitP39 fitM39 fitP40 fitM40 lo40 hi40 rows40 pos40 diskReplay)
theorem fitP41 : FitsBank R41.P := foldAnd_ok boundedP41
theorem fitM41 : FitsBank R41.M := foldAnd_ok boundedM41
theorem step41 : Weight.Shift P M R41.P R41.M :=
  Weight.everywhere (SideMask6.singleSquare reg41 fitP fitM fitP41 fitM41 pair41 rows41)
theorem fitP42 : FitsBank R42.P := foldAnd_ok boundedP42
theorem fitM42 : FitsBank R42.M := foldAnd_ok boundedM42
theorem step42 : Weight.Shift P M R42.P R42.M :=
  Weight.thenShift step41 (Weight.everywhere (SideMask6.singleSquare reg42 fitP41 fitM41 fitP42 fitM42 pair42 rows42))
theorem fitP43 : FitsBank R43.P := foldAnd_ok boundedP43
theorem fitM43 : FitsBank R43.M := foldAnd_ok boundedM43
theorem step43 : Weight.Shift P M R43.P R43.M :=
  Weight.thenShift step42 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg43 Weight.Disk3.good fitP42 fitM42 fitP43 fitM43 lo43 hi43 rows43 pos43 diskReplay)
theorem fitP44 : FitsBank R44.P := foldAnd_ok boundedP44
theorem fitM44 : FitsBank R44.M := foldAnd_ok boundedM44
theorem step44 : Weight.Shift P M R44.P R44.M :=
  Weight.everywhere (SideMask6.singleSquare reg44 fitP fitM fitP44 fitM44 pair44 rows44)
theorem fitP45 : FitsBank R45.P := foldAnd_ok boundedP45
theorem fitM45 : FitsBank R45.M := foldAnd_ok boundedM45
theorem step45 : Weight.Shift P M R45.P R45.M :=
  Weight.thenShift step44 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg45 Weight.Disk3.good fitP44 fitM44 fitP45 fitM45 lo45 hi45 rows45 pos45 diskReplay)
theorem fitP46 : FitsBank R46.P := foldAnd_ok boundedP46
theorem fitM46 : FitsBank R46.M := foldAnd_ok boundedM46
theorem step46 : Weight.Shift P M R46.P R46.M :=
  Weight.everywhere (SideMask6.singleSquare reg46 fitP fitM fitP46 fitM46 pair46 rows46)
theorem fitP47 : FitsBank R47.P := foldAnd_ok boundedP47
theorem fitM47 : FitsBank R47.M := foldAnd_ok boundedM47
theorem step47 : Weight.Shift P M R47.P R47.M :=
  Weight.thenShift step46 (Weight.everywhere (SideMask6.singleSquare reg47 fitP46 fitM46 fitP47 fitM47 pair47 rows47))
theorem fitP48 : FitsBank R48.P := foldAnd_ok boundedP48
theorem fitM48 : FitsBank R48.M := foldAnd_ok boundedM48
theorem step48 : Weight.Shift P M R48.P R48.M :=
  Weight.thenShift step47 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg48 Weight.Disk3.good fitP47 fitM47 fitP48 fitM48 lo48 hi48 rows48 pos48 diskReplay)
theorem fitP49 : FitsBank R49.P := foldAnd_ok boundedP49
theorem fitM49 : FitsBank R49.M := foldAnd_ok boundedM49
theorem step49 : Weight.Shift P M R49.P R49.M :=
  Weight.everywhere (SideMask6.singleSquare reg49 fitP fitM fitP49 fitM49 pair49 rows49)
theorem fitP50 : FitsBank R50.P := foldAnd_ok boundedP50
theorem fitM50 : FitsBank R50.M := foldAnd_ok boundedM50
theorem step50 : Weight.Shift P M R50.P R50.M :=
  Weight.thenShift step49 (Weight.Disk3.from_stencil (valid_pick 52) exact_angles reg50 Weight.Disk3.good fitP49 fitM49 fitP50 fitM50 lo50 hi50 rows50 pos50 diskReplay)
theorem dir0 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 0 guard :=
  ⟨R1.P,R1.M,Weight.Regional.lift step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 0) row0 scalar0 hx hy hz ht⟩
theorem dir1 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 1 guard :=
  ⟨R4.P,R4.M,Weight.Regional.lift step4, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP4 fitM4 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 2 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP10 fitM10 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 3 guard :=
  ⟨R13.P,R13.M,Weight.Regional.lift step13, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP13 fitM13 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 4 guard :=
  ⟨R16.P,R16.M,Weight.Regional.lift step16, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP16 fitM16 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 5 guard :=
  ⟨R18.P,R18.M,Weight.Regional.lift step18, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP18 fitM18 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 6 guard :=
  ⟨R22.P,R22.M,Weight.Regional.lift step22, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP22 fitM22 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 7 guard :=
  ⟨R24.P,R24.M,Weight.Regional.lift step24, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP24 fitM24 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 8 guard :=
  ⟨R32.P,R32.M,step32, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP32 fitM32 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 9 guard :=
  ⟨R35.P,R35.M,Weight.Regional.lift step35, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP35 fitM35 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 10 guard :=
  ⟨R37.P,R37.M,Weight.Regional.lift step37, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP37 fitM37 10) row10 scalar10 hx hy hz ht⟩
theorem dir11 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 11 guard :=
  ⟨R40.P,R40.M,Weight.Regional.lift step40, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP40 fitM40 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 12 guard :=
  ⟨R43.P,R43.M,Weight.Regional.lift step43, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP43 fitM43 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 13 guard :=
  ⟨R45.P,R45.M,Weight.Regional.lift step45, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP45 fitM45 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 14 guard :=
  ⟨R48.P,R48.M,Weight.Regional.lift step48, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP48 fitM48 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M 15 guard :=
  ⟨R50.P,R50.M,Weight.Regional.lift step50, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP50 fitM50 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Regional.Sign (Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280) P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 52) (Horizon.H 24830280) P M (Q (pick 52) Broad52.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 52) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (37/50) 52 :=
  sideOnGuard (F:=(Stencil.Tilt.region (pick 52) Weight.E52.matrix 24830280)) (n:=52) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price (Stencil.Tilt.scope Weight.E52.compared (by decide : 0 < (24830280:ℕ)) (by norm_num) (by norm_num [Horizon.H])) all_signs
end
end Thomson.PackedShell.S52
#print axioms Thomson.PackedShell.S52.pair_bound
