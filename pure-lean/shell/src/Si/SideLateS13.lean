import SideLateDisk
import SideMaskDelta
import ShellPhysicalKLBundleB
import ShellPhysicalKLReserve
import ShellPhysicalKLS13Rows
import ShellPhysicalKLS13Checks







namespace Thomson.PackedShell.S13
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
  Weight.thenShift step4 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg5 Weight.Disk3.good fitP4 fitM4 fitP5 fitM5 lo5 hi5 rows5 pos5 diskReplay)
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
  Weight.thenShift step12 (Weight.everywhere (SideMask6.singleSquare reg13 fitP12 fitM12 fitP13 fitM13 pair13 rows13))
theorem fitP14 : FitsBank R14.P := foldAnd_ok boundedP14
theorem fitM14 : FitsBank R14.M := foldAnd_ok boundedM14
theorem step14 : Weight.Shift P M R14.P R14.M :=
  Weight.thenShift step13 (Weight.everywhere (SideMask6.singleSquare reg14 fitP13 fitM13 fitP14 fitM14 pair14 rows14))
theorem fitP15 : FitsBank R15.P := foldAnd_ok boundedP15
theorem fitM15 : FitsBank R15.M := foldAnd_ok boundedM15
theorem step15 : Weight.Shift P M R15.P R15.M :=
  Weight.thenShift step14 (Weight.everywhere (SideMask6.singleSquare reg15 fitP14 fitM14 fitP15 fitM15 pair15 rows15))
theorem fitP16 : FitsBank R16.P := foldAnd_ok boundedP16
theorem fitM16 : FitsBank R16.M := foldAnd_ok boundedM16
theorem step16 : Weight.Shift P M R16.P R16.M :=
  Weight.thenShift step15 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg16 Weight.Disk3.good fitP15 fitM15 fitP16 fitM16 lo16 hi16 rows16 pos16 diskReplay)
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
  Weight.thenShift step19 (Weight.everywhere (SideMask6.singleSquare reg20 fitP19 fitM19 fitP20 fitM20 pair20 rows20))
theorem fitP21 : FitsBank R21.P := foldAnd_ok boundedP21
theorem fitM21 : FitsBank R21.M := foldAnd_ok boundedM21
theorem step21 : Weight.Shift P M R21.P R21.M :=
  Weight.thenShift step20 (Weight.everywhere (SideMask6.singleSquare reg21 fitP20 fitM20 fitP21 fitM21 pair21 rows21))
theorem fitP22 : FitsBank R22.P := foldAnd_ok boundedP22
theorem fitM22 : FitsBank R22.M := foldAnd_ok boundedM22
theorem step22 : Weight.Shift P M R22.P R22.M :=
  Weight.thenShift step21 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg22 Weight.Disk3.good fitP21 fitM21 fitP22 fitM22 lo22 hi22 rows22 pos22 diskReplay)
theorem fitP23 : FitsBank R23.P := foldAnd_ok boundedP23
theorem fitM23 : FitsBank R23.M := foldAnd_ok boundedM23
theorem step23 : Weight.Shift P M R23.P R23.M :=
  Weight.everywhere (SideMask6.singleSquare reg23 fitP fitM fitP23 fitM23 pair23 rows23)
theorem fitP24 : FitsBank R24.P := foldAnd_ok boundedP24
theorem fitM24 : FitsBank R24.M := foldAnd_ok boundedM24
theorem step24 : Weight.Shift P M R24.P R24.M :=
  Weight.thenShift step23 (Weight.everywhere (SideMask6.singleSquare reg24 fitP23 fitM23 fitP24 fitM24 pair24 rows24))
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
theorem step31 : Weight.Shift P M R31.P R31.M :=
  Weight.thenShift step30 (Weight.everywhere (SideMask6.singleSquare reg31 fitP30 fitM30 fitP31 fitM31 pair31 rows31))
theorem fitP32 : FitsBank R32.P := foldAnd_ok boundedP32
theorem fitM32 : FitsBank R32.M := foldAnd_ok boundedM32
theorem step32 : Weight.Shift P M R32.P R32.M :=
  Weight.thenShift step31 (Weight.everywhere (SideMask6.singleSquare reg32 fitP31 fitM31 fitP32 fitM32 pair32 rows32))
theorem fitP33 : FitsBank R33.P := foldAnd_ok boundedP33
theorem fitM33 : FitsBank R33.M := foldAnd_ok boundedM33
theorem step33 : Weight.Shift P M R33.P R33.M :=
  Weight.thenShift step32 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg33 Weight.Disk3.good fitP32 fitM32 fitP33 fitM33 lo33 hi33 rows33 pos33 diskReplay)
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
  Weight.thenShift step36 (Weight.everywhere (SideMask6.singleSquare reg37 fitP36 fitM36 fitP37 fitM37 pair37 rows37))
theorem fitP38 : FitsBank R38.P := foldAnd_ok boundedP38
theorem fitM38 : FitsBank R38.M := foldAnd_ok boundedM38
theorem step38 : Weight.Shift P M R38.P R38.M :=
  Weight.thenShift step37 (Weight.everywhere (SideMask6.singleSquare reg38 fitP37 fitM37 fitP38 fitM38 pair38 rows38))
theorem fitP39 : FitsBank R39.P := foldAnd_ok boundedP39
theorem fitM39 : FitsBank R39.M := foldAnd_ok boundedM39
theorem step39 : Weight.Shift P M R39.P R39.M :=
  Weight.thenShift step38 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg39 Weight.Disk3.good fitP38 fitM38 fitP39 fitM39 lo39 hi39 rows39 pos39 diskReplay)
theorem fitP40 : FitsBank R40.P := foldAnd_ok boundedP40
theorem fitM40 : FitsBank R40.M := foldAnd_ok boundedM40
theorem step40 : Weight.Shift P M R40.P R40.M :=
  Weight.everywhere (SideMask6.singleSquare reg40 fitP fitM fitP40 fitM40 pair40 rows40)
theorem fitP41 : FitsBank R41.P := foldAnd_ok boundedP41
theorem fitM41 : FitsBank R41.M := foldAnd_ok boundedM41
theorem step41 : Weight.Shift P M R41.P R41.M :=
  Weight.thenShift step40 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg41 Weight.Disk3.good fitP40 fitM40 fitP41 fitM41 lo41 hi41 rows41 pos41 diskReplay)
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
theorem step45 : Weight.Shift P M R45.P R45.M :=
  Weight.thenShift step44 (Weight.everywhere (SideMask6.singleSquare reg45 fitP44 fitM44 fitP45 fitM45 pair45 rows45))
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
  Weight.thenShift step49 (Weight.everywhere (SideMask6.singleSquare reg50 fitP49 fitM49 fitP50 fitM50 pair50 rows50))
theorem fitP51 : FitsBank R51.P := foldAnd_ok boundedP51
theorem fitM51 : FitsBank R51.M := foldAnd_ok boundedM51
theorem step51 : Weight.Shift P M R51.P R51.M :=
  Weight.thenShift step50 (Weight.everywhere (SideMask6.singleSquare reg51 fitP50 fitM50 fitP51 fitM51 pair51 rows51))
theorem fitP52 : FitsBank R52.P := foldAnd_ok boundedP52
theorem fitM52 : FitsBank R52.M := foldAnd_ok boundedM52
theorem step52 : Weight.Shift P M R52.P R52.M :=
  Weight.thenShift step51 (Weight.everywhere (SideMask6.singleSquare reg52 fitP51 fitM51 fitP52 fitM52 pair52 rows52))
theorem fitP53 : FitsBank R53.P := foldAnd_ok boundedP53
theorem fitM53 : FitsBank R53.M := foldAnd_ok boundedM53
theorem step53 : Weight.Shift P M R53.P R53.M :=
  Weight.thenShift step52 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg53 Weight.Disk3.good fitP52 fitM52 fitP53 fitM53 lo53 hi53 rows53 pos53 diskReplay)
theorem fitP54 : FitsBank R54.P := foldAnd_ok boundedP54
theorem fitM54 : FitsBank R54.M := foldAnd_ok boundedM54
theorem step54 : Weight.Shift P M R54.P R54.M :=
  Weight.everywhere (SideMask6.singleSquare reg54 fitP fitM fitP54 fitM54 pair54 rows54)
theorem fitP55 : FitsBank R55.P := foldAnd_ok boundedP55
theorem fitM55 : FitsBank R55.M := foldAnd_ok boundedM55
theorem step55 : Weight.Shift P M R55.P R55.M :=
  Weight.thenShift step54 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg55 Weight.Disk3.good fitP54 fitM54 fitP55 fitM55 lo55 hi55 rows55 pos55 diskReplay)
theorem fitP56 : FitsBank R56.P := foldAnd_ok boundedP56
theorem fitM56 : FitsBank R56.M := foldAnd_ok boundedM56
theorem step56 : Weight.Shift P M R56.P R56.M :=
  Weight.everywhere (SideMask6.singleSquare reg56 fitP fitM fitP56 fitM56 pair56 rows56)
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
  Weight.thenShift step58 (Weight.everywhere (SideMask6.singleSquare reg59 fitP58 fitM58 fitP59 fitM59 pair59 rows59))
theorem fitP60 : FitsBank R60.P := foldAnd_ok boundedP60
theorem fitM60 : FitsBank R60.M := foldAnd_ok boundedM60
theorem step60 : Weight.Shift P M R60.P R60.M :=
  Weight.thenShift step59 (Weight.everywhere (SideMask6.singleSquare reg60 fitP59 fitM59 fitP60 fitM60 pair60 rows60))
theorem fitP61 : FitsBank R61.P := foldAnd_ok boundedP61
theorem fitM61 : FitsBank R61.M := foldAnd_ok boundedM61
theorem step61 : Weight.Shift P M R61.P R61.M :=
  Weight.thenShift step60 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg61 Weight.Disk3.good fitP60 fitM60 fitP61 fitM61 lo61 hi61 rows61 pos61 diskReplay)
theorem fitP62 : FitsBank R62.P := foldAnd_ok boundedP62
theorem fitM62 : FitsBank R62.M := foldAnd_ok boundedM62
theorem step62 : Weight.Shift P M R62.P R62.M :=
  Weight.everywhere (SideMask6.singleSquare reg62 fitP fitM fitP62 fitM62 pair62 rows62)
theorem fitP63 : FitsBank R63.P := foldAnd_ok boundedP63
theorem fitM63 : FitsBank R63.M := foldAnd_ok boundedM63
theorem step63 : Weight.Shift P M R63.P R63.M :=
  Weight.thenShift step62 (Weight.everywhere (SideMask6.singleSquare reg63 fitP62 fitM62 fitP63 fitM63 pair63 rows63))
theorem fitP64 : FitsBank R64.P := foldAnd_ok boundedP64
theorem fitM64 : FitsBank R64.M := foldAnd_ok boundedM64
theorem step64 : Weight.Shift P M R64.P R64.M :=
  Weight.thenShift step63 (Weight.everywhere (SideMask6.singleSquare reg64 fitP63 fitM63 fitP64 fitM64 pair64 rows64))
theorem fitP65 : FitsBank R65.P := foldAnd_ok boundedP65
theorem fitM65 : FitsBank R65.M := foldAnd_ok boundedM65
theorem step65 : Weight.Shift P M R65.P R65.M :=
  Weight.thenShift step64 (Weight.everywhere (SideMask6.singleSquare reg65 fitP64 fitM64 fitP65 fitM65 pair65 rows65))
theorem fitP66 : FitsBank R66.P := foldAnd_ok boundedP66
theorem fitM66 : FitsBank R66.M := foldAnd_ok boundedM66
theorem step66 : Weight.Shift P M R66.P R66.M :=
  Weight.thenShift step65 (Weight.everywhere (SideMask6.singleSquare reg66 fitP65 fitM65 fitP66 fitM66 pair66 rows66))
theorem fitP67 : FitsBank R67.P := foldAnd_ok boundedP67
theorem fitM67 : FitsBank R67.M := foldAnd_ok boundedM67
theorem step67 : Weight.Shift P M R67.P R67.M :=
  Weight.thenShift step66 (Weight.everywhere (SideMask6.singleSquare reg67 fitP66 fitM66 fitP67 fitM67 pair67 rows67))
theorem fitP68 : FitsBank R68.P := foldAnd_ok boundedP68
theorem fitM68 : FitsBank R68.M := foldAnd_ok boundedM68
theorem step68 : Weight.Shift P M R68.P R68.M :=
  Weight.thenShift step67 (Weight.everywhere (SideMask6.singleSquare reg68 fitP67 fitM67 fitP68 fitM68 pair68 rows68))
theorem fitP69 : FitsBank R69.P := foldAnd_ok boundedP69
theorem fitM69 : FitsBank R69.M := foldAnd_ok boundedM69
theorem step69 : Weight.Shift P M R69.P R69.M :=
  Weight.thenShift step68 (Weight.everywhere (SideMask6.singleSquare reg69 fitP68 fitM68 fitP69 fitM69 pair69 rows69))
theorem fitP70 : FitsBank R70.P := foldAnd_ok boundedP70
theorem fitM70 : FitsBank R70.M := foldAnd_ok boundedM70
theorem step70 : Weight.Shift P M R70.P R70.M :=
  Weight.thenShift step69 (Weight.everywhere (SideMask6.singleSquare reg70 fitP69 fitM69 fitP70 fitM70 pair70 rows70))
theorem fitP71 : FitsBank R71.P := foldAnd_ok boundedP71
theorem fitM71 : FitsBank R71.M := foldAnd_ok boundedM71
theorem step71 : Weight.Shift P M R71.P R71.M :=
  Weight.thenShift step70 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg71 Weight.Disk3.good fitP70 fitM70 fitP71 fitM71 lo71 hi71 rows71 pos71 diskReplay)
theorem fitP72 : FitsBank R72.P := foldAnd_ok boundedP72
theorem fitM72 : FitsBank R72.M := foldAnd_ok boundedM72
theorem step72 : Weight.Shift P M R72.P R72.M :=
  Weight.everywhere (SideMask6.singleSquare reg72 fitP fitM fitP72 fitM72 pair72 rows72)
theorem fitP73 : FitsBank R73.P := foldAnd_ok boundedP73
theorem fitM73 : FitsBank R73.M := foldAnd_ok boundedM73
theorem step73 : Weight.Shift P M R73.P R73.M :=
  Weight.thenShift step72 (Weight.everywhere (SideMask6.singleSquare reg73 fitP72 fitM72 fitP73 fitM73 pair73 rows73))
theorem fitP74 : FitsBank R74.P := foldAnd_ok boundedP74
theorem fitM74 : FitsBank R74.M := foldAnd_ok boundedM74
theorem step74 : Weight.Shift P M R74.P R74.M :=
  Weight.thenShift step73 (Weight.everywhere (SideMask6.singleSquare reg74 fitP73 fitM73 fitP74 fitM74 pair74 rows74))
theorem fitP75 : FitsBank R75.P := foldAnd_ok boundedP75
theorem fitM75 : FitsBank R75.M := foldAnd_ok boundedM75
theorem step75 : Weight.Shift P M R75.P R75.M :=
  Weight.thenShift step74 (Weight.everywhere (SideMask6.singleSquare reg75 fitP74 fitM74 fitP75 fitM75 pair75 rows75))
theorem fitP76 : FitsBank R76.P := foldAnd_ok boundedP76
theorem fitM76 : FitsBank R76.M := foldAnd_ok boundedM76
theorem step76 : Weight.Shift P M R76.P R76.M :=
  Weight.thenShift step75 (Weight.everywhere (SideMask6.singleSquare reg76 fitP75 fitM75 fitP76 fitM76 pair76 rows76))
theorem fitP77 : FitsBank R77.P := foldAnd_ok boundedP77
theorem fitM77 : FitsBank R77.M := foldAnd_ok boundedM77
theorem step77 : Weight.Shift P M R77.P R77.M :=
  Weight.thenShift step76 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg77 Weight.Disk3.good fitP76 fitM76 fitP77 fitM77 lo77 hi77 rows77 pos77 diskReplay)
theorem fitP78 : FitsBank R78.P := foldAnd_ok boundedP78
theorem fitM78 : FitsBank R78.M := foldAnd_ok boundedM78
theorem step78 : Weight.Shift P M R78.P R78.M :=
  Weight.everywhere (SideMask6.singleSquare reg78 fitP fitM fitP78 fitM78 pair78 rows78)
theorem fitP79 : FitsBank R79.P := foldAnd_ok boundedP79
theorem fitM79 : FitsBank R79.M := foldAnd_ok boundedM79
theorem step79 : Weight.Shift P M R79.P R79.M :=
  Weight.thenShift step78 (Weight.everywhere (SideMask6.singleSquare reg79 fitP78 fitM78 fitP79 fitM79 pair79 rows79))
theorem fitP80 : FitsBank R80.P := foldAnd_ok boundedP80
theorem fitM80 : FitsBank R80.M := foldAnd_ok boundedM80
theorem step80 : Weight.Shift P M R80.P R80.M :=
  Weight.thenShift step79 (Weight.everywhere (SideMask6.singleSquare reg80 fitP79 fitM79 fitP80 fitM80 pair80 rows80))
theorem fitP81 : FitsBank R81.P := foldAnd_ok boundedP81
theorem fitM81 : FitsBank R81.M := foldAnd_ok boundedM81
theorem step81 : Weight.Shift P M R81.P R81.M :=
  Weight.thenShift step80 (Weight.everywhere (SideMask6.singleSquare reg81 fitP80 fitM80 fitP81 fitM81 pair81 rows81))
theorem fitP82 : FitsBank R82.P := foldAnd_ok boundedP82
theorem fitM82 : FitsBank R82.M := foldAnd_ok boundedM82
theorem step82 : Weight.Shift P M R82.P R82.M :=
  Weight.thenShift step81 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg82 Weight.Disk3.good fitP81 fitM81 fitP82 fitM82 lo82 hi82 rows82 pos82 diskReplay)
theorem fitP83 : FitsBank R83.P := foldAnd_ok boundedP83
theorem fitM83 : FitsBank R83.M := foldAnd_ok boundedM83
theorem step83 : Weight.Shift P M R83.P R83.M :=
  Weight.everywhere (SideMask6.singleSquare reg83 fitP fitM fitP83 fitM83 pair83 rows83)
theorem fitP84 : FitsBank R84.P := foldAnd_ok boundedP84
theorem fitM84 : FitsBank R84.M := foldAnd_ok boundedM84
theorem step84 : Weight.Shift P M R84.P R84.M :=
  Weight.thenShift step83 (Weight.everywhere (SideMask6.singleSquare reg84 fitP83 fitM83 fitP84 fitM84 pair84 rows84))
theorem fitP85 : FitsBank R85.P := foldAnd_ok boundedP85
theorem fitM85 : FitsBank R85.M := foldAnd_ok boundedM85
theorem step85 : Weight.Shift P M R85.P R85.M :=
  Weight.thenShift step84 (Weight.everywhere (SideMask6.singleSquare reg85 fitP84 fitM84 fitP85 fitM85 pair85 rows85))
theorem fitP86 : FitsBank R86.P := foldAnd_ok boundedP86
theorem fitM86 : FitsBank R86.M := foldAnd_ok boundedM86
theorem step86 : Weight.Shift P M R86.P R86.M :=
  Weight.thenShift step85 (Weight.everywhere (SideMask6.singleSquare reg86 fitP85 fitM85 fitP86 fitM86 pair86 rows86))
theorem fitP87 : FitsBank R87.P := foldAnd_ok boundedP87
theorem fitM87 : FitsBank R87.M := foldAnd_ok boundedM87
theorem step87 : Weight.Shift P M R87.P R87.M :=
  Weight.thenShift step86 (Weight.everywhere (SideMask6.singleSquare reg87 fitP86 fitM86 fitP87 fitM87 pair87 rows87))
theorem fitP88 : FitsBank R88.P := foldAnd_ok boundedP88
theorem fitM88 : FitsBank R88.M := foldAnd_ok boundedM88
theorem step88 : Weight.Shift P M R88.P R88.M :=
  Weight.thenShift step87 (Weight.everywhere (SideMask6.singleSquare reg88 fitP87 fitM87 fitP88 fitM88 pair88 rows88))
theorem fitP89 : FitsBank R89.P := foldAnd_ok boundedP89
theorem fitM89 : FitsBank R89.M := foldAnd_ok boundedM89
theorem step89 : Weight.Shift P M R89.P R89.M :=
  Weight.thenShift step88 (Weight.everywhere (SideMask6.singleSquare reg89 fitP88 fitM88 fitP89 fitM89 pair89 rows89))
theorem fitP90 : FitsBank R90.P := foldAnd_ok boundedP90
theorem fitM90 : FitsBank R90.M := foldAnd_ok boundedM90
theorem step90 : Weight.Shift P M R90.P R90.M :=
  Weight.thenShift step89 (Weight.everywhere (SideMask6.singleSquare reg90 fitP89 fitM89 fitP90 fitM90 pair90 rows90))
theorem fitP91 : FitsBank R91.P := foldAnd_ok boundedP91
theorem fitM91 : FitsBank R91.M := foldAnd_ok boundedM91
theorem step91 : Weight.Shift P M R91.P R91.M :=
  Weight.thenShift step90 (Weight.everywhere (SideMask6.singleSquare reg91 fitP90 fitM90 fitP91 fitM91 pair91 rows91))
theorem fitP92 : FitsBank R92.P := foldAnd_ok boundedP92
theorem fitM92 : FitsBank R92.M := foldAnd_ok boundedM92
theorem step92 : Weight.Shift P M R92.P R92.M :=
  Weight.thenShift step91 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg92 Weight.Disk3.good fitP91 fitM91 fitP92 fitM92 lo92 hi92 rows92 pos92 diskReplay)
theorem fitP93 : FitsBank R93.P := foldAnd_ok boundedP93
theorem fitM93 : FitsBank R93.M := foldAnd_ok boundedM93
theorem step93 : Weight.Shift P M R93.P R93.M :=
  Weight.everywhere (SideMask6.singleSquare reg93 fitP fitM fitP93 fitM93 pair93 rows93)
theorem fitP94 : FitsBank R94.P := foldAnd_ok boundedP94
theorem fitM94 : FitsBank R94.M := foldAnd_ok boundedM94
theorem step94 : Weight.Shift P M R94.P R94.M :=
  Weight.thenShift step93 (Weight.everywhere (SideMask6.singleSquare reg94 fitP93 fitM93 fitP94 fitM94 pair94 rows94))
theorem fitP95 : FitsBank R95.P := foldAnd_ok boundedP95
theorem fitM95 : FitsBank R95.M := foldAnd_ok boundedM95
theorem step95 : Weight.Shift P M R95.P R95.M :=
  Weight.thenShift step94 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg95 Weight.Disk3.good fitP94 fitM94 fitP95 fitM95 lo95 hi95 rows95 pos95 diskReplay)
theorem fitP96 : FitsBank R96.P := foldAnd_ok boundedP96
theorem fitM96 : FitsBank R96.M := foldAnd_ok boundedM96
theorem step96 : Weight.Shift P M R96.P R96.M :=
  Weight.everywhere (SideMask6.singleSquare reg96 fitP fitM fitP96 fitM96 pair96 rows96)
theorem fitP97 : FitsBank R97.P := foldAnd_ok boundedP97
theorem fitM97 : FitsBank R97.M := foldAnd_ok boundedM97
theorem step97 : Weight.Shift P M R97.P R97.M :=
  Weight.thenShift step96 (Weight.everywhere (SideMask6.singleSquare reg97 fitP96 fitM96 fitP97 fitM97 pair97 rows97))
theorem fitP98 : FitsBank R98.P := foldAnd_ok boundedP98
theorem fitM98 : FitsBank R98.M := foldAnd_ok boundedM98
theorem step98 : Weight.Shift P M R98.P R98.M :=
  Weight.thenShift step97 (Weight.everywhere (SideMask6.singleSquare reg98 fitP97 fitM97 fitP98 fitM98 pair98 rows98))
theorem fitP99 : FitsBank R99.P := foldAnd_ok boundedP99
theorem fitM99 : FitsBank R99.M := foldAnd_ok boundedM99
theorem step99 : Weight.Shift P M R99.P R99.M :=
  Weight.thenShift step98 (Weight.everywhere (SideMask6.singleSquare reg99 fitP98 fitM98 fitP99 fitM99 pair99 rows99))
theorem fitP100 : FitsBank R100.P := foldAnd_ok boundedP100
theorem fitM100 : FitsBank R100.M := foldAnd_ok boundedM100
theorem step100 : Weight.Shift P M R100.P R100.M :=
  Weight.thenShift step99 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg100 Weight.Disk3.good fitP99 fitM99 fitP100 fitM100 lo100 hi100 rows100 pos100 diskReplay)
theorem fitP101 : FitsBank R101.P := foldAnd_ok boundedP101
theorem fitM101 : FitsBank R101.M := foldAnd_ok boundedM101
theorem step101 : Weight.Shift P M R101.P R101.M :=
  Weight.everywhere (SideMask6.singleSquare reg101 fitP fitM fitP101 fitM101 pair101 rows101)
theorem fitP102 : FitsBank R102.P := foldAnd_ok boundedP102
theorem fitM102 : FitsBank R102.M := foldAnd_ok boundedM102
theorem step102 : Weight.Shift P M R102.P R102.M :=
  Weight.thenShift step101 (Weight.everywhere (SideMask6.singleSquare reg102 fitP101 fitM101 fitP102 fitM102 pair102 rows102))
theorem fitP103 : FitsBank R103.P := foldAnd_ok boundedP103
theorem fitM103 : FitsBank R103.M := foldAnd_ok boundedM103
theorem step103 : Weight.Shift P M R103.P R103.M :=
  Weight.thenShift step102 (Weight.everywhere (SideMask6.singleSquare reg103 fitP102 fitM102 fitP103 fitM103 pair103 rows103))
theorem fitP104 : FitsBank R104.P := foldAnd_ok boundedP104
theorem fitM104 : FitsBank R104.M := foldAnd_ok boundedM104
theorem step104 : Weight.Shift P M R104.P R104.M :=
  Weight.thenShift step103 (Weight.everywhere (SideMask6.singleSquare reg104 fitP103 fitM103 fitP104 fitM104 pair104 rows104))
theorem fitP105 : FitsBank R105.P := foldAnd_ok boundedP105
theorem fitM105 : FitsBank R105.M := foldAnd_ok boundedM105
theorem step105 : Weight.Shift P M R105.P R105.M :=
  Weight.thenShift step104 (Weight.everywhere (SideMask6.singleSquare reg105 fitP104 fitM104 fitP105 fitM105 pair105 rows105))
theorem fitP106 : FitsBank R106.P := foldAnd_ok boundedP106
theorem fitM106 : FitsBank R106.M := foldAnd_ok boundedM106
theorem step106 : Weight.Shift P M R106.P R106.M :=
  Weight.thenShift step105 (Weight.everywhere (SideMask6.singleSquare reg106 fitP105 fitM105 fitP106 fitM106 pair106 rows106))
theorem fitP107 : FitsBank R107.P := foldAnd_ok boundedP107
theorem fitM107 : FitsBank R107.M := foldAnd_ok boundedM107
theorem step107 : Weight.Shift P M R107.P R107.M :=
  Weight.thenShift step106 (Weight.everywhere (SideMask6.singleSquare reg107 fitP106 fitM106 fitP107 fitM107 pair107 rows107))
theorem fitP108 : FitsBank R108.P := foldAnd_ok boundedP108
theorem fitM108 : FitsBank R108.M := foldAnd_ok boundedM108
theorem step108 : Weight.Shift P M R108.P R108.M :=
  Weight.thenShift step107 (Weight.everywhere (SideMask6.singleSquare reg108 fitP107 fitM107 fitP108 fitM108 pair108 rows108))
theorem fitP109 : FitsBank R109.P := foldAnd_ok boundedP109
theorem fitM109 : FitsBank R109.M := foldAnd_ok boundedM109
theorem step109 : Weight.Shift P M R109.P R109.M :=
  Weight.thenShift step108 (Weight.Disk3.from_stencil (valid_pick 13) exact_angles reg109 Weight.Disk3.good fitP108 fitM108 fitP109 fitM109 lo109 hi109 rows109 pos109 diskReplay)
theorem dir0 : Weight.Sign P M 0 guard :=
  ⟨R5.P,R5.M,step5, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP5 fitM5 0) row0 scalar0 hx hy hz ht⟩
theorem dir1 : Weight.Sign P M 1 guard :=
  ⟨R16.P,R16.M,step16, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP16 fitM16 1) row1 scalar1 hx hy hz ht⟩
theorem dir2 : Weight.Sign P M 2 guard :=
  ⟨R22.P,R22.M,step22, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP22 fitM22 2) row2 scalar2 hx hy hz ht⟩
theorem dir3 : Weight.Sign P M 3 guard :=
  ⟨R33.P,R33.M,step33, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP33 fitM33 3) row3 scalar3 hx hy hz ht⟩
theorem dir4 : Weight.Sign P M 4 guard :=
  ⟨R39.P,R39.M,step39, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP39 fitM39 4) row4 scalar4 hx hy hz ht⟩
theorem dir5 : Weight.Sign P M 5 guard :=
  ⟨R41.P,R41.M,step41, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP41 fitM41 5) row5 scalar5 hx hy hz ht⟩
theorem dir6 : Weight.Sign P M 6 guard :=
  ⟨R53.P,R53.M,step53, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP53 fitM53 6) row6 scalar6 hx hy hz ht⟩
theorem dir7 : Weight.Sign P M 7 guard :=
  ⟨R55.P,R55.M,step55, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP55 fitM55 7) row7 scalar7 hx hy hz ht⟩
theorem dir8 : Weight.Sign P M 8 guard :=
  ⟨R61.P,R61.M,step61, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP61 fitM61 8) row8 scalar8 hx hy hz ht⟩
theorem dir9 : Weight.Sign P M 9 guard :=
  ⟨R71.P,R71.M,step71, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP71 fitM71 9) row9 scalar9 hx hy hz ht⟩
theorem dir10 : Weight.Sign P M 10 guard :=
  ⟨R77.P,R77.M,step77, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP77 fitM77 10) row10 scalar10 hx hy hz ht⟩
theorem dir11 : Weight.Sign P M 11 guard :=
  ⟨R82.P,R82.M,step82, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP82 fitM82 11) row11 scalar11 hx hy hz ht⟩
theorem dir12 : Weight.Sign P M 12 guard :=
  ⟨R92.P,R92.M,step92, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP92 fitM92 12) row12 scalar12 hx hy hz ht⟩
theorem dir13 : Weight.Sign P M 13 guard :=
  ⟨R95.P,R95.M,step95, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP95 fitM95 13) row13 scalar13 hx hy hz ht⟩
theorem dir14 : Weight.Sign P M 14 guard :=
  ⟨R100.P,R100.M,step100, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP100 fitM100 14) row14 scalar14 hx hy hz ht⟩
theorem dir15 : Weight.Sign P M 15 guard :=
  ⟨R109.P,R109.M,step109, fun _ _ _ _ hx hy hz ht => Plane.Glass.on_orthant (signed_fit fitP109 fitM109 15) row15 scalar15 hx hy hz ht⟩
theorem all_signs : ∀ f < 16, Weight.Sign P M f guard :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit dir0) dir1) dir2) dir3) dir4) dir5) dir6) dir7) dir8) dir9) dir10) dir11) dir12) dir13) dir14) dir15)

open Stencil
theorem exact_price : sourceInside (pick 13) (Horizon.H 24830280) P M (Q (pick 13) Broad13.source) :=
  Horizon.check_price (by decide : 0 < 24830280) (valid_pick 13) fitP fitM good_q good_sq good_neg
    sq_low sq_high price_low price_high exact_angles exact_source exact_jet
theorem pair_bound : SideOne (37/50) 13 :=
  sideOnDisk (n:=13) (j:=24830280) (by decide) (by norm_num) (by norm_num [Horizon.H]) (by decide +kernel) exact_price all_signs
end
end Thomson.PackedShell.S13
#print axioms Thomson.PackedShell.S13.pair_bound
