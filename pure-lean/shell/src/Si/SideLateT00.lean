import SideLateDisk
import SideMaskDelta
import SidePrefixMetric
import SideElCheck00
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLT00Rows
import ShellPhysicalKLT00Checks









namespace Thomson.PackedShell.T00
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
  (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg0 Weight.Disk3.good fitP fitM fitP0 fitM0 lo0 hi0 rows0 pos0 diskReplay)
theorem fitP1 : FitsBank R1.P := foldAnd_ok boundedP1
theorem fitM1 : FitsBank R1.M := foldAnd_ok boundedM1
theorem step1 : Weight.Shift P M R1.P R1.M :=
  Weight.everywhere (SideMask6.singleSquare reg1 fitP fitM fitP1 fitM1 pair1 rows1)
theorem fitP2 : FitsBank R2.P := foldAnd_ok boundedP2
theorem fitM2 : FitsBank R2.M := foldAnd_ok boundedM2
theorem step2 : Weight.Shift P M R2.P R2.M :=
  Weight.thenShift step1 (Weight.everywhere (SideMask6.singleSquare reg2 fitP1 fitM1 fitP2 fitM2 pair2 rows2))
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
  Weight.thenShift step4 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg5 Weight.Disk3.good fitP4 fitM4 fitP5 fitM5 lo5 hi5 rows5 pos5 diskReplay)
theorem fitP6 : FitsBank R6.P := foldAnd_ok boundedP6
theorem fitM6 : FitsBank R6.M := foldAnd_ok boundedM6
theorem step6 : Weight.Shift P M R6.P R6.M :=
  Weight.everywhere (SideMask6.singleSquare reg6 fitP fitM fitP6 fitM6 pair6 rows6)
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
theorem step9 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R9.P R9.M :=
  Weight.Regional.attach step8 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg9 Weight.E00.good fitP8 fitM8 fitP9 fitM9 lo9 hi9 rows9 pos9 ellReplay (fun z hz => Weight.E00.nonneg _ z hz.1))
theorem fitP10 : FitsBank R10.P := foldAnd_ok boundedP10
theorem fitM10 : FitsBank R10.M := foldAnd_ok boundedM10
theorem step10 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R10.P R10.M :=
  Weight.Regional.compose step9 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg10 Weight.E00.cash fitP9 fitM9 fitP10 fitM10 lo10 hi10 rows10 pos10 capReplay (Stencil.Near.nonneg _))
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
  Weight.thenShift step12 (Weight.everywhere (SideMask6.singleSquare reg13 fitP12 fitM12 fitP13 fitM13 pair13 rows13))
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.everywhere (SideMask6.singleSquare reg14 fitP13 fitM13 fitP14 fitM14 pair14 rows14))
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.thenShift step14 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg15 Weight.Disk3.good fitP14 fitM14 fitP15 fitM15 lo15 hi15 rows15 pos15 diskReplay)
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.everywhere (SideMask6.singleSquare reg16 fitP fitM fitP16 fitM16 pair16 rows16)
theorem fitP17 : FitsBank R17.P := foldAnd_ok boundedP17
theorem fitM17 : FitsBank R17.M := foldAnd_ok boundedM17
theorem step17 : Weight.Shift P M R17.P R17.M :=
  Weight.thenShift step16 (Weight.everywhere (SideMask6.singleSquare reg17 fitP16 fitM16 fitP17 fitM17 pair17 rows17))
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
  Weight.thenShift step19 (Weight.everywhere (SideMask6.singleSquare reg20 fitP19 fitM19 fitP20 fitM20 pair20 rows20))
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.thenShift step20 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg21 Weight.Disk3.good fitP20 fitM20 fitP21 fitM21 lo21 hi21 rows21 pos21 diskReplay)
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.everywhere (SideMask6.singleSquare reg22 fitP fitM fitP22 fitM22 pair22 rows22)
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.thenShift step22 (Weight.everywhere (SideMask6.singleSquare reg23 fitP22 fitM22 fitP23 fitM23 pair23 rows23))
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.thenShift step23 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg24 Weight.Disk3.good fitP23 fitM23 fitP24 fitM24 lo24 hi24 rows24 pos24 diskReplay)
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
  Weight.thenShift step28 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg29 Weight.Disk3.good fitP28 fitM28 fitP29 fitM29 lo29 hi29 rows29 pos29 diskReplay)
theorem fitP30 : FitsBank R30.P := foldAnd_ok boundedP30
theorem fitM30 : FitsBank R30.M := foldAnd_ok boundedM30
theorem step30 : Weight.Shift P M R30.P R30.M :=
  Weight.everywhere (SideMask6.singleSquare reg30 fitP fitM fitP30 fitM30 pair30 rows30)
theorem fitP31 : FitsBank R31.P := foldAnd_ok boundedP31
theorem fitM31 : FitsBank R31.M := foldAnd_ok boundedM31
theorem step31 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R31.P R31.M :=
  Weight.Regional.attach step30 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg31 Weight.E00.good fitP30 fitM30 fitP31 fitM31 lo31 hi31 rows31 pos31 ellReplay (fun z hz => Weight.E00.nonneg _ z hz.1))
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Shift P M R32.P R32.M :=
  Weight.everywhere (SideMask6.singleSquare reg32 fitP fitM fitP32 fitM32 pair32 rows32)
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
theorem step36 : Weight.Shift P M R36.P R36.M :=
  Weight.thenShift step35 (Weight.everywhere (SideMask6.singleSquare reg36 fitP35 fitM35 fitP36 fitM36 pair36 rows36))
theorem fitP37 : FitsBank R37.P := foldAnd_ok boundedP37
theorem fitM37 : FitsBank R37.M := foldAnd_ok boundedM37
theorem step37 : Weight.Shift P M R37.P R37.M :=
  Weight.thenShift step36 (Weight.everywhere (SideMask6.singleSquare reg37 fitP36 fitM36 fitP37 fitM37 pair37 rows37))
theorem fitP38 : FitsBank R38.P := foldAnd_ok boundedP38
theorem fitM38 : FitsBank R38.M := foldAnd_ok boundedM38
theorem step38 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R38.P R38.M :=
  Weight.Regional.attach step37 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg38 Weight.E00.good fitP37 fitM37 fitP38 fitM38 lo38 hi38 rows38 pos38 ellReplay (fun z hz => Weight.E00.nonneg _ z hz.1))
theorem fitP39 : FitsBank R39.P := foldAnd_ok boundedP39
theorem fitM39 : FitsBank R39.M := foldAnd_ok boundedM39
theorem step39 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R39.P R39.M :=
  Weight.Regional.compose step38 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg39 Weight.E00.cash fitP38 fitM38 fitP39 fitM39 lo39 hi39 rows39 pos39 capReplay (Stencil.Near.nonneg _))
theorem fitP40 : FitsBank R40.P := foldAnd_ok boundedP40
theorem fitM40 : FitsBank R40.M := foldAnd_ok boundedM40
theorem step40 : Weight.Shift P M R40.P R40.M :=
  Weight.everywhere (SideMask6.singleSquare reg40 fitP fitM fitP40 fitM40 pair40 rows40)
theorem fitP41 : FitsBank R41.P := foldAnd_ok boundedP41
theorem fitM41 : FitsBank R41.M := foldAnd_ok boundedM41
theorem step41 : Weight.Shift P M R41.P R41.M :=
  Weight.thenShift step40 (Weight.everywhere (SideMask6.singleSquare reg41 fitP40 fitM40 fitP41 fitM41 pair41 rows41))
theorem fitP42 : FitsBank R42.P := foldAnd_ok boundedP42
theorem fitM42 : FitsBank R42.M := foldAnd_ok boundedM42
theorem step42 : Weight.Shift P M R42.P R42.M :=
  Weight.thenShift step41 (Weight.everywhere (SideMask6.singleSquare reg42 fitP41 fitM41 fitP42 fitM42 pair42 rows42))
theorem fitP43 : FitsBank R43.P := foldAnd_ok boundedP43
theorem fitM43 : FitsBank R43.M := foldAnd_ok boundedM43
theorem step43 : Weight.Shift P M R43.P R43.M :=
  Weight.thenShift step42 (Weight.everywhere (SideMask6.singleSquare reg43 fitP42 fitM42 fitP43 fitM43 pair43 rows43))
theorem fitP44 : FitsBank R44.P := foldAnd_ok boundedP44
theorem fitM44 : FitsBank R44.M := foldAnd_ok boundedM44
theorem step44 : Weight.Shift P M R44.P R44.M :=
  Weight.thenShift step43 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg44 Weight.Disk3.good fitP43 fitM43 fitP44 fitM44 lo44 hi44 rows44 pos44 diskReplay)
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
  Weight.thenShift step47 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg48 Weight.Disk3.good fitP47 fitM47 fitP48 fitM48 lo48 hi48 rows48 pos48 diskReplay)
theorem fitP49 : FitsBank R49.P := foldAnd_ok boundedP49
theorem fitM49 : FitsBank R49.M := foldAnd_ok boundedM49
theorem step49 : Weight.Shift P M R49.P R49.M :=
  Weight.everywhere (SideMask6.singleSquare reg49 fitP fitM fitP49 fitM49 pair49 rows49)
theorem fitP50 : FitsBank R50.P := foldAnd_ok boundedP50
theorem fitM50 : FitsBank R50.M := foldAnd_ok boundedM50
theorem step50 : Weight.Shift P M R50.P R50.M :=
  Weight.thenShift step49 (Weight.everywhere (SideMask6.singleSquare reg50 fitP49 fitM49 fitP50 fitM50 pair50 rows50))
theorem fitP51 : FitsBank R51.P := foldAnd_ok boundedP51
theorem fitM51 : FitsBank R51.M := foldAnd_ok boundedM51
theorem step51 : Weight.Shift P M R51.P R51.M :=
  Weight.thenShift step50 (Weight.everywhere (SideMask6.singleSquare reg51 fitP50 fitM50 fitP51 fitM51 pair51 rows51))
theorem fitP52 : FitsBank R52.P := foldAnd_ok boundedP52
theorem fitM52 : FitsBank R52.M := foldAnd_ok boundedM52
theorem step52 : Weight.Shift P M R52.P R52.M :=
  Weight.thenShift step51 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg52 Weight.Disk3.good fitP51 fitM51 fitP52 fitM52 lo52 hi52 rows52 pos52 diskReplay)
theorem fitP53 : FitsBank R53.P := foldAnd_ok boundedP53
theorem fitM53 : FitsBank R53.M := foldAnd_ok boundedM53
theorem step53 : Weight.Shift P M R53.P R53.M :=
  Weight.everywhere (SideMask6.singleSquare reg53 fitP fitM fitP53 fitM53 pair53 rows53)
theorem fitP54 : FitsBank R54.P := foldAnd_ok boundedP54
theorem fitM54 : FitsBank R54.M := foldAnd_ok boundedM54
theorem step54 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R54.P R54.M :=
  Weight.Regional.attach step53 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg54 Weight.E00.good fitP53 fitM53 fitP54 fitM54 lo54 hi54 rows54 pos54 ellReplay (fun z hz => Weight.E00.nonneg _ z hz.1))
theorem fitP55 : FitsBank R55.P := foldAnd_ok boundedP55
theorem fitM55 : FitsBank R55.M := foldAnd_ok boundedM55
theorem step55 : Weight.Shift P M R55.P R55.M :=
  Weight.everywhere (SideMask6.singleSquare reg55 fitP fitM fitP55 fitM55 pair55 rows55)
theorem fitP56 : FitsBank R56.P := foldAnd_ok boundedP56
theorem fitM56 : FitsBank R56.M := foldAnd_ok boundedM56
theorem step56 : Weight.Shift P M R56.P R56.M :=
  Weight.thenShift step55 (Weight.everywhere (SideMask6.singleSquare reg56 fitP55 fitM55 fitP56 fitM56 pair56 rows56))
theorem fitP57 : FitsBank R57.P := foldAnd_ok boundedP57
theorem fitM57 : FitsBank R57.M := foldAnd_ok boundedM57
theorem step57 : Weight.Shift P M R57.P R57.M :=
  Weight.thenShift step56 (Weight.everywhere (SideMask6.singleSquare reg57 fitP56 fitM56 fitP57 fitM57 pair57 rows57))
theorem fitP58 : FitsBank R58.P := foldAnd_ok boundedP58
theorem fitM58 : FitsBank R58.M := foldAnd_ok boundedM58
theorem step58 : Weight.Shift P M R58.P R58.M :=
  Weight.thenShift step57 (Weight.everywhere (SideMask6.singleSquare reg58 fitP57 fitM57 fitP58 fitM58 pair58 rows58))
theorem fitP59 : FitsBank R59.P := foldAnd_ok boundedP59
theorem fitM59 : FitsBank R59.M := foldAnd_ok boundedM59
theorem step59 : Weight.Shift P M R59.P R59.M :=
  Weight.thenShift step58 (Weight.Disk3.from_stencil (valid_pick 0) exact_angles reg59 Weight.Disk3.good fitP58 fitM58 fitP59 fitM59 lo59 hi59 rows59 pos59 diskReplay)
theorem fitP60 : FitsBank R60.P := foldAnd_ok boundedP60
theorem fitM60 : FitsBank R60.M := foldAnd_ok boundedM60
theorem step60 : Weight.Shift P M R60.P R60.M :=
  Weight.everywhere (SideMask6.singleSquare reg60 fitP fitM fitP60 fitM60 pair60 rows60)
theorem fitP61 : FitsBank R61.P := foldAnd_ok boundedP61
theorem fitM61 : FitsBank R61.M := foldAnd_ok boundedM61
theorem step61 : Weight.Shift P M R61.P R61.M :=
  Weight.thenShift step60 (Weight.everywhere (SideMask6.singleSquare reg61 fitP60 fitM60 fitP61 fitM61 pair61 rows61))
theorem fitP62 : FitsBank R62.P := foldAnd_ok boundedP62
theorem fitM62 : FitsBank R62.M := foldAnd_ok boundedM62
theorem step62 : Weight.Shift P M R62.P R62.M :=
  Weight.thenShift step61 (Weight.everywhere (SideMask6.singleSquare reg62 fitP61 fitM61 fitP62 fitM62 pair62 rows62))
theorem fitP63 : FitsBank R63.P := foldAnd_ok boundedP63
theorem fitM63 : FitsBank R63.M := foldAnd_ok boundedM63
theorem step63 : Weight.Shift P M R63.P R63.M :=
  Weight.thenShift step62 (Weight.everywhere (SideMask6.singleSquare reg63 fitP62 fitM62 fitP63 fitM63 pair63 rows63))
theorem fitP64 : FitsBank R64.P := foldAnd_ok boundedP64
theorem fitM64 : FitsBank R64.M := foldAnd_ok boundedM64
theorem step64 : Weight.Regional.Shift (Stencil.Near.region (pick 0) Weight.E00.matrix) P M R64.P R64.M :=
  Weight.Regional.attach step63 (Weight.Regional.from_stencil (valid_pick 0) exact_angles reg64 Weight.E00.good fitP63 fitM63 fitP64 fitM64 lo64 hi64 rows64 pos64 ellReplay (fun z hz => Weight.E00.nonneg _ z hz.1))
theorem dir0 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 0 guard :=
  ⟨R0.P,R0.M,Weight.Regional.lift step0, fun _ _ _ _ hx hy hz ht => slab_to_real (signed_fit fitP0 fitM0 0) (by decide +kernel) (foldAnd_ok row0) hx hy hz ht⟩
theorem dir1 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 1 guard :=
  ⟨R5.P,R5.M,Weight.Regional.lift step5, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP5 fitM5 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 2 guard :=
  ⟨R10.P,R10.M,step10, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP10 fitM10 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 3 guard :=
  ⟨R15.P,R15.M,Weight.Regional.lift step15, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP15 fitM15 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 4 guard :=
  ⟨R21.P,R21.M,Weight.Regional.lift step21, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP21 fitM21 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 5 guard :=
  ⟨R24.P,R24.M,Weight.Regional.lift step24, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP24 fitM24 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 6 guard :=
  ⟨R29.P,R29.M,Weight.Regional.lift step29, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP29 fitM29 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 7 guard :=
  ⟨R31.P,R31.M,step31, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP31 fitM31 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 8 guard :=
  ⟨R39.P,R39.M,step39, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP39 fitM39 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 9 guard :=
  ⟨R44.P,R44.M,Weight.Regional.lift step44, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP44 fitM44 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 10 guard :=
  ⟨R0.P,R0.M,Weight.Regional.lift step0, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP0 fitM0 10) row10 scalar2 hx hy hz ht⟩
theorem dir11 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 11 guard :=
  ⟨R48.P,R48.M,Weight.Regional.lift step48, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP48 fitM48 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 12 guard :=
  ⟨R52.P,R52.M,Weight.Regional.lift step52, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP52 fitM52 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 13 guard :=
  ⟨R54.P,R54.M,step54, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP54 fitM54 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 14 guard :=
  ⟨R59.P,R59.M,Weight.Regional.lift step59, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP59 fitM59 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M 15 guard :=
  ⟨R64.P,R64.M,step64, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP64 fitM64 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Regional.Sign (Stencil.Near.region (pick 0) Weight.E00.matrix) P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 0) (Horizon.H 24830280) P M (Q (pick 0) Broad00.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 0) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (36577/50000) 0 :=
  sideOnGuard (F:=(Stencil.Near.region (pick 0) Weight.E00.matrix)) (n:=0) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price (Stencil.Near.scope Weight.E00.compared) all_signs
end
end Thomson.PackedShell.T00
#print axioms Thomson.PackedShell.T00.pair_bound
