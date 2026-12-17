import SideLateDisk
import SideMaskDelta
import SideJetCap
import SideElCheck17
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLS17Rows
import ShellPhysicalKLS17Checks









namespace Thomson.PackedShell.S17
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
  Weight.thenShift step0 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg1 Weight.Disk3.good fitP0 fitM0 fitP1 fitM1 lo1 hi1 rows1 pos1 diskReplay)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.everywhere (SideMask6.singleSquare reg2 fitP fitM fitP2 fitM2 pair2 rows2)
theorem fitP3 : FitsBank R3.P := foldAnd_ok boundedP3
theorem fitM3 : FitsBank R3.M := foldAnd_ok boundedM3
theorem step3 : Weight.Shift P M R3.P R3.M :=
  Weight.thenShift step2 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg3 Weight.Disk3.good fitP2 fitM2 fitP3 fitM3 lo3 hi3 rows3 pos3 diskReplay)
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
theorem step6 : Weight.Regional.Shift (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M R6.P R6.M :=
  Weight.Regional.attach step5 (Weight.Regional.from_stencil (valid_pick 17) exact_angles reg6 Weight.E17.good fitP5 fitM5 fitP6 fitM6 lo6 hi6 rows6 pos6 ellReplay (fun z hz => Weight.E17.nonneg _ z hz.1))
theorem fitP7 : FitsBank R7.P := foldAnd_ok boundedP7
theorem fitM7 : FitsBank R7.M := foldAnd_ok boundedM7
theorem step7 : Weight.Regional.Shift (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M R7.P R7.M :=
  Weight.Regional.compose step6 (Weight.Regional.from_stencil (valid_pick 17) exact_angles reg7 Weight.E17.cash fitP6 fitM6 fitP7 fitM7 lo7 hi7 rows7 pos7 capReplay (Stencil.Tilt.nonneg _ (by decide : 0 < (24830280:ℕ))))
theorem fitP8 : FitsBank R8.P := foldAnd_ok boundedP8
theorem fitM8 : FitsBank R8.M := foldAnd_ok boundedM8
theorem step8 : Weight.Shift P M R8.P R8.M :=
  Weight.everywhere (SideMask6.singleSquare reg8 fitP fitM fitP8 fitM8 pair8 rows8)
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
  Weight.thenShift step11 (Weight.everywhere (SideMask6.singleSquare reg12 fitP11 fitM11 fitP12 fitM12 pair12 rows12))
theorem fitP13 : FitsBank R13.P := foldAnd_ok boundedP13
theorem fitM13 : FitsBank R13.M := foldAnd_ok boundedM13
theorem step13 : Weight.Shift P M R13.P R13.M :=
  Weight.thenShift step12 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg13 Weight.Disk3.good fitP12 fitM12 fitP13 fitM13 lo13 hi13 rows13 pos13 diskReplay)
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.everywhere (SideMask6.singleSquare reg14 fitP fitM fitP14 fitM14 pair14 rows14)
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.everywhere (SideMask6.singleSquare reg15 fitP fitM fitP15 fitM15 pair15 rows15)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.thenShift step15 (Weight.everywhere (SideMask6.singleSquare reg16 fitP15 fitM15 fitP16 fitM16 pair16 rows16))
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg17 Weight.Disk3.good fitP16 fitM16 fitP17 fitM17 lo17 hi17 rows17 pos17 diskReplay)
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
  Weight.thenShift step19 (Weight.everywhere (SideMask6.singleSquare reg20 fitP19 fitM19 fitP20 fitM20 pair20 rows20))
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.thenShift step20 (Weight.everywhere (SideMask6.singleSquare reg21 fitP20 fitM20 fitP21 fitM21 pair21 rows21))
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.everywhere (SideMask6.singleSquare reg22 fitP21 fitM21 fitP22 fitM22 pair22 rows22))
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.thenShift step22 (Weight.everywhere (SideMask6.singleSquare reg23 fitP22 fitM22 fitP23 fitM23 pair23 rows23))
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.thenShift step23 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg24 Weight.Disk3.good fitP23 fitM23 fitP24 fitM24 lo24 hi24 rows24 pos24 diskReplay)
theorem fitP25 : FitsBank R25.P := foldAnd_ok boundedP25
theorem fitM25 : FitsBank R25.M := foldAnd_ok boundedM25
theorem step25 : Weight.Shift P M R25.P R25.M :=
  Weight.everywhere (SideMask6.singleSquare reg25 fitP fitM fitP25 fitM25 pair25 rows25)
theorem fitP26 : FitsBank R26.P := foldAnd_ok boundedP26
theorem fitM26 : FitsBank R26.M := foldAnd_ok boundedM26
theorem step26 : Weight.Regional.Shift (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M R26.P R26.M :=
  Weight.Regional.attach step25 (Weight.Regional.from_stencil (valid_pick 17) exact_angles reg26 Weight.E17.good fitP25 fitM25 fitP26 fitM26 lo26 hi26 rows26 pos26 ellReplay (fun z hz => Weight.E17.nonneg _ z hz.1))
theorem fitP27 : FitsBank R27.P := foldAnd_ok boundedP27
theorem fitM27 : FitsBank R27.M := foldAnd_ok boundedM27
theorem step27 : Weight.Shift P M R27.P R27.M :=
  Weight.everywhere (SideMask6.singleSquare reg27 fitP fitM fitP27 fitM27 pair27 rows27)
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
theorem step31 : Weight.Shift P M R31.P R31.M :=
  Weight.thenShift step30 (Weight.everywhere (SideMask6.singleSquare reg31 fitP30 fitM30 fitP31 fitM31 pair31 rows31))
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Shift P M R32.P R32.M :=
  Weight.thenShift step31 (Weight.everywhere (SideMask6.singleSquare reg32 fitP31 fitM31 fitP32 fitM32 pair32 rows32))
theorem fitP33 : FitsBank R33.P := foldAnd_ok boundedP33
theorem fitM33 : FitsBank R33.M := foldAnd_ok boundedM33
theorem step33 : Weight.Shift P M R33.P R33.M :=
  Weight.thenShift step32 (Weight.everywhere (SideMask6.singleSquare reg33 fitP32 fitM32 fitP33 fitM33 pair33 rows33))
theorem fitP34 : FitsBank R34.P := foldAnd_ok boundedP34
theorem fitM34 : FitsBank R34.M := foldAnd_ok boundedM34
theorem step34 : Weight.Shift P M R34.P R34.M :=
  Weight.thenShift step33 (Weight.everywhere (SideMask6.singleSquare reg34 fitP33 fitM33 fitP34 fitM34 pair34 rows34))
theorem fitP35 : FitsBank R35.P := foldAnd_ok boundedP35
theorem fitM35 : FitsBank R35.M := foldAnd_ok boundedM35
theorem step35 : Weight.Shift P M R35.P R35.M :=
  Weight.thenShift step34 (Weight.everywhere (SideMask6.singleSquare reg35 fitP34 fitM34 fitP35 fitM35 pair35 rows35))
theorem fitP36 : FitsBank R36.P := foldAnd_ok boundedP36
theorem fitM36 : FitsBank R36.M := foldAnd_ok boundedM36
theorem step36 : Weight.Regional.Shift (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M R36.P R36.M :=
  Weight.Regional.attach step35 (Weight.Regional.from_stencil (valid_pick 17) exact_angles reg36 Weight.E17.good fitP35 fitM35 fitP36 fitM36 lo36 hi36 rows36 pos36 ellReplay (fun z hz => Weight.E17.nonneg _ z hz.1))
theorem fitP37 : FitsBank R37.P := foldAnd_ok boundedP37
theorem fitM37 : FitsBank R37.M := foldAnd_ok boundedM37
theorem step37 : Weight.Shift P M R37.P R37.M :=
  Weight.everywhere (SideMask6.singleSquare reg37 fitP fitM fitP37 fitM37 pair37 rows37)
theorem fitP38 : FitsBank R38.P := foldAnd_ok boundedP38
theorem fitM38 : FitsBank R38.M := foldAnd_ok boundedM38
theorem step38 : Weight.Shift P M R38.P R38.M :=
  Weight.thenShift step37 (Weight.everywhere (SideMask6.singleSquare reg38 fitP37 fitM37 fitP38 fitM38 pair38 rows38))
theorem fitP39 : FitsBank R39.P := foldAnd_ok boundedP39
theorem fitM39 : FitsBank R39.M := foldAnd_ok boundedM39
theorem step39 : Weight.Shift P M R39.P R39.M :=
  Weight.thenShift step38 (Weight.everywhere (SideMask6.singleSquare reg39 fitP38 fitM38 fitP39 fitM39 pair39 rows39))
theorem fitP40 : FitsBank R40.P := foldAnd_ok boundedP40
theorem fitM40 : FitsBank R40.M := foldAnd_ok boundedM40
theorem step40 : Weight.Shift P M R40.P R40.M :=
  Weight.thenShift step39 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg40 Weight.Disk3.good fitP39 fitM39 fitP40 fitM40 lo40 hi40 rows40 pos40 diskReplay)
theorem fitP41 : FitsBank R41.P := foldAnd_ok boundedP41
theorem fitM41 : FitsBank R41.M := foldAnd_ok boundedM41
theorem step41 : Weight.Shift P M R41.P R41.M :=
  Weight.everywhere (SideMask6.singleSquare reg41 fitP fitM fitP41 fitM41 pair41 rows41)
theorem fitP42 : FitsBank R42.P := foldAnd_ok boundedP42
theorem fitM42 : FitsBank R42.M := foldAnd_ok boundedM42
theorem step42 : Weight.Shift P M R42.P R42.M :=
  Weight.thenShift step41 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg42 Weight.Disk3.good fitP41 fitM41 fitP42 fitM42 lo42 hi42 rows42 pos42 diskReplay)
theorem fitP43 : FitsBank R43.P := foldAnd_ok boundedP43
theorem fitM43 : FitsBank R43.M := foldAnd_ok boundedM43
theorem step43 : Weight.Shift P M R43.P R43.M :=
  Weight.everywhere (SideMask6.singleSquare reg43 fitP fitM fitP43 fitM43 pair43 rows43)
theorem fitP44 : FitsBank R44.P := foldAnd_ok boundedP44
theorem fitM44 : FitsBank R44.M := foldAnd_ok boundedM44
theorem step44 : Weight.Shift P M R44.P R44.M :=
  Weight.thenShift step43 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg44 Weight.Disk3.good fitP43 fitM43 fitP44 fitM44 lo44 hi44 rows44 pos44 diskReplay)
theorem fitP45 : FitsBank R45.P := foldAnd_ok boundedP45
theorem fitM45 : FitsBank R45.M := foldAnd_ok boundedM45
theorem step45 : Weight.Shift P M R45.P R45.M :=
  Weight.everywhere (SideMask6.singleSquare reg45 fitP fitM fitP45 fitM45 pair45 rows45)
theorem fitP46 : FitsBank R46.P := foldAnd_ok boundedP46
theorem fitM46 : FitsBank R46.M := foldAnd_ok boundedM46
theorem step46 : Weight.Shift P M R46.P R46.M :=
  Weight.thenShift step45 (Weight.everywhere (SideMask6.singleSquare reg46 fitP45 fitM45 fitP46 fitM46 pair46 rows46))
theorem fitP47 : FitsBank R47.P := foldAnd_ok boundedP47
theorem fitM47 : FitsBank R47.M := foldAnd_ok boundedM47
theorem step47 : Weight.Shift P M R47.P R47.M :=
  Weight.thenShift step46 (Weight.everywhere (SideMask6.singleSquare reg47 fitP46 fitM46 fitP47 fitM47 pair47 rows47))
theorem fitP48 : FitsBank R48.P := foldAnd_ok boundedP48
theorem fitM48 : FitsBank R48.M := foldAnd_ok boundedM48
theorem step48 : Weight.Shift P M R48.P R48.M :=
  Weight.thenShift step47 (Weight.everywhere (SideMask6.singleSquare reg48 fitP47 fitM47 fitP48 fitM48 pair48 rows48))
theorem fitP49 : FitsBank R49.P := foldAnd_ok boundedP49
theorem fitM49 : FitsBank R49.M := foldAnd_ok boundedM49
theorem step49 : Weight.Shift P M R49.P R49.M :=
  Weight.thenShift step48 (Weight.everywhere (SideMask6.singleSquare reg49 fitP48 fitM48 fitP49 fitM49 pair49 rows49))
theorem fitP50 : FitsBank R50.P := foldAnd_ok boundedP50
theorem fitM50 : FitsBank R50.M := foldAnd_ok boundedM50
theorem step50 : Weight.Shift P M R50.P R50.M :=
  Weight.thenShift step49 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg50 Weight.Disk3.good fitP49 fitM49 fitP50 fitM50 lo50 hi50 rows50 pos50 diskReplay)
theorem fitP51 : FitsBank R51.P := foldAnd_ok boundedP51
theorem fitM51 : FitsBank R51.M := foldAnd_ok boundedM51
theorem step51 : Weight.Shift P M R51.P R51.M :=
  Weight.everywhere (SideMask6.singleSquare reg51 fitP fitM fitP51 fitM51 pair51 rows51)
theorem fitP52 : FitsBank R52.P := foldAnd_ok boundedP52
theorem fitM52 : FitsBank R52.M := foldAnd_ok boundedM52
theorem step52 : Weight.Regional.Shift (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M R52.P R52.M :=
  Weight.Regional.attach step51 (Weight.Regional.from_stencil (valid_pick 17) exact_angles reg52 Weight.E17.good fitP51 fitM51 fitP52 fitM52 lo52 hi52 rows52 pos52 ellReplay (fun z hz => Weight.E17.nonneg _ z hz.1))
theorem fitP53 : FitsBank R53.P := foldAnd_ok boundedP53
theorem fitM53 : FitsBank R53.M := foldAnd_ok boundedM53
theorem step53 : Weight.Shift P M R53.P R53.M :=
  Weight.everywhere (SideMask6.singleSquare reg53 fitP fitM fitP53 fitM53 pair53 rows53)
theorem fitP54 : FitsBank R54.P := foldAnd_ok boundedP54
theorem fitM54 : FitsBank R54.M := foldAnd_ok boundedM54
theorem step54 : Weight.Shift P M R54.P R54.M :=
  Weight.thenShift step53 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg54 Weight.Disk3.good fitP53 fitM53 fitP54 fitM54 lo54 hi54 rows54 pos54 diskReplay)
theorem fitP55 : FitsBank R55.P := foldAnd_ok boundedP55
theorem fitM55 : FitsBank R55.M := foldAnd_ok boundedM55
theorem step55 : Weight.Shift P M R55.P R55.M :=
  Weight.everywhere (SideMask6.singleSquare reg55 fitP fitM fitP55 fitM55 pair55 rows55)
theorem fitP56 : FitsBank R56.P := foldAnd_ok boundedP56
theorem fitM56 : FitsBank R56.M := foldAnd_ok boundedM56
theorem step56 : Weight.Shift P M R56.P R56.M :=
  Weight.thenShift step55 (Weight.Disk3.from_stencil (valid_pick 17) exact_angles reg56 Weight.Disk3.good fitP55 fitM55 fitP56 fitM56 lo56 hi56 rows56 pos56 diskReplay)
theorem dir0 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 0 guard :=
  ⟨R1.P,R1.M,Weight.Regional.lift step1, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP1 fitM1 0) row0 scalar0 hx hy hz ht⟩
theorem dir1 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 1 guard :=
  ⟨R3.P,R3.M,Weight.Regional.lift step3, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP3 fitM3 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 2 guard :=
  ⟨R7.P,R7.M,step7, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP7 fitM7 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 3 guard :=
  ⟨R13.P,R13.M,Weight.Regional.lift step13, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP13 fitM13 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 4 guard :=
  ⟨R14.P,R14.M,Weight.Regional.lift step14, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP14 fitM14 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 5 guard :=
  ⟨R17.P,R17.M,Weight.Regional.lift step17, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP17 fitM17 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 6 guard :=
  ⟨R24.P,R24.M,Weight.Regional.lift step24, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP24 fitM24 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 7 guard :=
  ⟨R26.P,R26.M,step26, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP26 fitM26 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 8 guard :=
  ⟨R36.P,R36.M,step36, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP36 fitM36 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 9 guard :=
  ⟨R40.P,R40.M,Weight.Regional.lift step40, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP40 fitM40 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 10 guard :=
  ⟨R42.P,R42.M,Weight.Regional.lift step42, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP42 fitM42 10) row10 scalar10 hx hy hz ht⟩
theorem dir11 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 11 guard :=
  ⟨R44.P,R44.M,Weight.Regional.lift step44, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP44 fitM44 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 12 guard :=
  ⟨R50.P,R50.M,Weight.Regional.lift step50, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP50 fitM50 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 13 guard :=
  ⟨R52.P,R52.M,step52, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP52 fitM52 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 14 guard :=
  ⟨R54.P,R54.M,Weight.Regional.lift step54, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP54 fitM54 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M 15 guard :=
  ⟨R56.P,R56.M,Weight.Regional.lift step56, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP56 fitM56 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Regional.Sign (Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280) P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 17) (Horizon.H 24830280) P M (Q (pick 17) Broad17.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 17) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (37/50) 17 :=
  sideOnGuard (F:=(Stencil.Tilt.region (pick 17) Weight.E17.matrix 24830280)) (n:=17) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price (Stencil.Tilt.scope Weight.E17.compared (by decide : 0 < (24830280:ℕ)) (by norm_num) (by norm_num [Horizon.H])) all_signs
end
end Thomson.PackedShell.S17
#print axioms Thomson.PackedShell.S17.pair_bound
