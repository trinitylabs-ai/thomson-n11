import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLT00
namespace Thomson.PackedShell.T00
open Convolution Stencil
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
#time theorem good_q : valid q = true := by decide +kernel
#time theorem good_sq : valid dq = true := by decide +kernel
#time theorem good_neg : valid neg = true := by decide +kernel
#time theorem sq_low : squareLo q dq = true := by decide +kernel
#time theorem sq_high : squareHi q dq = true := by decide +kernel
#time theorem price_low : lowPrice dq neg P = true := by decide +kernel
#time theorem price_high : highPrice dq neg M = true := by decide +kernel
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 0) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad00.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 24830280 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : replay 8 params R0.reg R0.source := by decide +kernel
#time theorem pos0 : Weight.positive R0.source = true := by decide +kernel
#time theorem lo0 : Weight.lo R0.reg Weight.Disk3.reg P R0.P = true := by decide +kernel
#time theorem hi0 : Weight.hi R0.reg Weight.Disk3.reg M R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : SideMask6.accepts R1.reg = true := by decide +kernel
#time theorem pair1 : SideMask6.paired R1.reg P M R1.P R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : SideMask6.accepts R2.reg = true := by decide +kernel
#time theorem pair2 : SideMask6.paired R2.reg R1.P R1.M R2.P R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : SideMask6.accepts R3.reg = true := by decide +kernel
#time theorem pair3 : SideMask6.paired R3.reg R2.P R2.M R3.P R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : SideMask6.accepts R4.reg = true := by decide +kernel
#time theorem pair4 : SideMask6.paired R4.reg R3.P R3.M R4.P R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : replay 8 params R5.reg R5.source := by decide +kernel
#time theorem pos5 : Weight.positive R5.source = true := by decide +kernel
#time theorem lo5 : Weight.lo R5.reg Weight.Disk3.reg R4.P R5.P = true := by decide +kernel
#time theorem hi5 : Weight.hi R5.reg Weight.Disk3.reg R4.M R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : SideMask6.accepts R6.reg = true := by decide +kernel
#time theorem pair6 : SideMask6.paired R6.reg P M R6.P R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : SideMask6.accepts R7.reg = true := by decide +kernel
#time theorem pair7 : SideMask6.paired R7.reg R6.P R6.M R7.P R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : SideMask6.accepts R8.reg = true := by decide +kernel
#time theorem pair8 : SideMask6.paired R8.reg R7.P R7.M R8.P R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : replay 8 params R9.reg R9.source := by decide +kernel
#time theorem pos9 : Weight.positive R9.source = true := by decide +kernel
#time theorem lo9 : Weight.lo R9.reg Weight.E00.reg R8.P R9.P = true := by decide +kernel
#time theorem hi9 : Weight.hi R9.reg Weight.E00.reg R8.M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 8 params R10.reg R10.source := by decide +kernel
#time theorem pos10 : Weight.positive R10.source = true := by decide +kernel
#time theorem lo10 : Weight.lo R10.reg Weight.E00.shellJet R9.P R10.P = true := by decide +kernel
#time theorem hi10 : Weight.hi R10.reg Weight.E00.shellJet R9.M R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : SideMask6.accepts R11.reg = true := by decide +kernel
#time theorem pair11 : SideMask6.paired R11.reg P M R11.P R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : SideMask6.accepts R12.reg = true := by decide +kernel
#time theorem pair12 : SideMask6.paired R12.reg R11.P R11.M R12.P R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : SideMask6.accepts R13.reg = true := by decide +kernel
#time theorem pair13 : SideMask6.paired R13.reg R12.P R12.M R13.P R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : SideMask6.accepts R14.reg = true := by decide +kernel
#time theorem pair14 : SideMask6.paired R14.reg R13.P R13.M R14.P R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : replay 8 params R15.reg R15.source := by decide +kernel
#time theorem pos15 : Weight.positive R15.source = true := by decide +kernel
#time theorem lo15 : Weight.lo R15.reg Weight.Disk3.reg R14.P R15.P = true := by decide +kernel
#time theorem hi15 : Weight.hi R15.reg Weight.Disk3.reg R14.M R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem pair16 : SideMask6.paired R16.reg P M R16.P R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : SideMask6.accepts R17.reg = true := by decide +kernel
#time theorem pair17 : SideMask6.paired R17.reg R16.P R16.M R17.P R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem pair18 : SideMask6.paired R18.reg R17.P R17.M R18.P R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : SideMask6.accepts R19.reg = true := by decide +kernel
#time theorem pair19 : SideMask6.paired R19.reg R18.P R18.M R19.P R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : SideMask6.accepts R20.reg = true := by decide +kernel
#time theorem pair20 : SideMask6.paired R20.reg R19.P R19.M R20.P R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : replay 8 params R21.reg R21.source := by decide +kernel
#time theorem pos21 : Weight.positive R21.source = true := by decide +kernel
#time theorem lo21 : Weight.lo R21.reg Weight.Disk3.reg R20.P R21.P = true := by decide +kernel
#time theorem hi21 : Weight.hi R21.reg Weight.Disk3.reg R20.M R21.M = true := by decide +kernel
#time theorem reg22 : valid R22.reg = true := by decide +kernel
#time theorem rows22 : SideMask6.accepts R22.reg = true := by decide +kernel
#time theorem pair22 : SideMask6.paired R22.reg P M R22.P R22.M = true := by decide +kernel
#time theorem reg23 : valid R23.reg = true := by decide +kernel
#time theorem rows23 : SideMask6.accepts R23.reg = true := by decide +kernel
#time theorem pair23 : SideMask6.paired R23.reg R22.P R22.M R23.P R23.M = true := by decide +kernel
#time theorem reg24 : valid R24.reg = true := by decide +kernel
#time theorem rows24 : replay 8 params R24.reg R24.source := by decide +kernel
#time theorem pos24 : Weight.positive R24.source = true := by decide +kernel
#time theorem lo24 : Weight.lo R24.reg Weight.Disk3.reg R23.P R24.P = true := by decide +kernel
#time theorem hi24 : Weight.hi R24.reg Weight.Disk3.reg R23.M R24.M = true := by decide +kernel
#time theorem reg25 : valid R25.reg = true := by decide +kernel
#time theorem rows25 : SideMask6.accepts R25.reg = true := by decide +kernel
#time theorem pair25 : SideMask6.paired R25.reg P M R25.P R25.M = true := by decide +kernel
#time theorem reg26 : valid R26.reg = true := by decide +kernel
#time theorem rows26 : SideMask6.accepts R26.reg = true := by decide +kernel
#time theorem pair26 : SideMask6.paired R26.reg R25.P R25.M R26.P R26.M = true := by decide +kernel
#time theorem reg27 : valid R27.reg = true := by decide +kernel
#time theorem rows27 : SideMask6.accepts R27.reg = true := by decide +kernel
#time theorem pair27 : SideMask6.paired R27.reg R26.P R26.M R27.P R27.M = true := by decide +kernel
#time theorem reg28 : valid R28.reg = true := by decide +kernel
#time theorem rows28 : SideMask6.accepts R28.reg = true := by decide +kernel
#time theorem pair28 : SideMask6.paired R28.reg R27.P R27.M R28.P R28.M = true := by decide +kernel
#time theorem reg29 : valid R29.reg = true := by decide +kernel
#time theorem rows29 : replay 8 params R29.reg R29.source := by decide +kernel
#time theorem pos29 : Weight.positive R29.source = true := by decide +kernel
#time theorem lo29 : Weight.lo R29.reg Weight.Disk3.reg R28.P R29.P = true := by decide +kernel
#time theorem hi29 : Weight.hi R29.reg Weight.Disk3.reg R28.M R29.M = true := by decide +kernel
#time theorem reg30 : valid R30.reg = true := by decide +kernel
#time theorem rows30 : SideMask6.accepts R30.reg = true := by decide +kernel
#time theorem pair30 : SideMask6.paired R30.reg P M R30.P R30.M = true := by decide +kernel
#time theorem reg31 : valid R31.reg = true := by decide +kernel
#time theorem rows31 : replay 8 params R31.reg R31.source := by decide +kernel
#time theorem pos31 : Weight.positive R31.source = true := by decide +kernel
#time theorem lo31 : Weight.lo R31.reg Weight.E00.reg R30.P R31.P = true := by decide +kernel
#time theorem hi31 : Weight.hi R31.reg Weight.E00.reg R30.M R31.M = true := by decide +kernel
#time theorem reg32 : valid R32.reg = true := by decide +kernel
#time theorem rows32 : SideMask6.accepts R32.reg = true := by decide +kernel
#time theorem pair32 : SideMask6.paired R32.reg P M R32.P R32.M = true := by decide +kernel
#time theorem reg33 : valid R33.reg = true := by decide +kernel
#time theorem rows33 : SideMask6.accepts R33.reg = true := by decide +kernel
#time theorem pair33 : SideMask6.paired R33.reg R32.P R32.M R33.P R33.M = true := by decide +kernel
#time theorem reg34 : valid R34.reg = true := by decide +kernel
#time theorem rows34 : SideMask6.accepts R34.reg = true := by decide +kernel
#time theorem pair34 : SideMask6.paired R34.reg R33.P R33.M R34.P R34.M = true := by decide +kernel
#time theorem reg35 : valid R35.reg = true := by decide +kernel
#time theorem rows35 : SideMask6.accepts R35.reg = true := by decide +kernel
#time theorem pair35 : SideMask6.paired R35.reg R34.P R34.M R35.P R35.M = true := by decide +kernel
#time theorem reg36 : valid R36.reg = true := by decide +kernel
#time theorem rows36 : SideMask6.accepts R36.reg = true := by decide +kernel
#time theorem pair36 : SideMask6.paired R36.reg R35.P R35.M R36.P R36.M = true := by decide +kernel
#time theorem reg37 : valid R37.reg = true := by decide +kernel
#time theorem rows37 : SideMask6.accepts R37.reg = true := by decide +kernel
#time theorem pair37 : SideMask6.paired R37.reg R36.P R36.M R37.P R37.M = true := by decide +kernel
#time theorem reg38 : valid R38.reg = true := by decide +kernel
#time theorem rows38 : replay 8 params R38.reg R38.source := by decide +kernel
#time theorem pos38 : Weight.positive R38.source = true := by decide +kernel
#time theorem lo38 : Weight.lo R38.reg Weight.E00.reg R37.P R38.P = true := by decide +kernel
#time theorem hi38 : Weight.hi R38.reg Weight.E00.reg R37.M R38.M = true := by decide +kernel
#time theorem reg39 : valid R39.reg = true := by decide +kernel
#time theorem rows39 : replay 8 params R39.reg R39.source := by decide +kernel
#time theorem pos39 : Weight.positive R39.source = true := by decide +kernel
#time theorem lo39 : Weight.lo R39.reg Weight.E00.shellJet R38.P R39.P = true := by decide +kernel
#time theorem hi39 : Weight.hi R39.reg Weight.E00.shellJet R38.M R39.M = true := by decide +kernel
#time theorem reg40 : valid R40.reg = true := by decide +kernel
#time theorem rows40 : SideMask6.accepts R40.reg = true := by decide +kernel
#time theorem pair40 : SideMask6.paired R40.reg P M R40.P R40.M = true := by decide +kernel
#time theorem reg41 : valid R41.reg = true := by decide +kernel
#time theorem rows41 : SideMask6.accepts R41.reg = true := by decide +kernel
#time theorem pair41 : SideMask6.paired R41.reg R40.P R40.M R41.P R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : SideMask6.accepts R42.reg = true := by decide +kernel
#time theorem pair42 : SideMask6.paired R42.reg R41.P R41.M R42.P R42.M = true := by decide +kernel
#time theorem reg43 : valid R43.reg = true := by decide +kernel
#time theorem rows43 : SideMask6.accepts R43.reg = true := by decide +kernel
#time theorem pair43 : SideMask6.paired R43.reg R42.P R42.M R43.P R43.M = true := by decide +kernel
#time theorem reg44 : valid R44.reg = true := by decide +kernel
#time theorem rows44 : replay 8 params R44.reg R44.source := by decide +kernel
#time theorem pos44 : Weight.positive R44.source = true := by decide +kernel
#time theorem lo44 : Weight.lo R44.reg Weight.Disk3.reg R43.P R44.P = true := by decide +kernel
#time theorem hi44 : Weight.hi R44.reg Weight.Disk3.reg R43.M R44.M = true := by decide +kernel
#time theorem reg45 : valid R45.reg = true := by decide +kernel
#time theorem rows45 : SideMask6.accepts R45.reg = true := by decide +kernel
#time theorem pair45 : SideMask6.paired R45.reg P M R45.P R45.M = true := by decide +kernel
#time theorem reg46 : valid R46.reg = true := by decide +kernel
#time theorem rows46 : SideMask6.accepts R46.reg = true := by decide +kernel
#time theorem pair46 : SideMask6.paired R46.reg R45.P R45.M R46.P R46.M = true := by decide +kernel
#time theorem reg47 : valid R47.reg = true := by decide +kernel
#time theorem rows47 : SideMask6.accepts R47.reg = true := by decide +kernel
#time theorem pair47 : SideMask6.paired R47.reg R46.P R46.M R47.P R47.M = true := by decide +kernel
#time theorem reg48 : valid R48.reg = true := by decide +kernel
#time theorem rows48 : replay 8 params R48.reg R48.source := by decide +kernel
#time theorem pos48 : Weight.positive R48.source = true := by decide +kernel
#time theorem lo48 : Weight.lo R48.reg Weight.Disk3.reg R47.P R48.P = true := by decide +kernel
#time theorem hi48 : Weight.hi R48.reg Weight.Disk3.reg R47.M R48.M = true := by decide +kernel
#time theorem reg49 : valid R49.reg = true := by decide +kernel
#time theorem rows49 : SideMask6.accepts R49.reg = true := by decide +kernel
#time theorem pair49 : SideMask6.paired R49.reg P M R49.P R49.M = true := by decide +kernel
#time theorem reg50 : valid R50.reg = true := by decide +kernel
#time theorem rows50 : SideMask6.accepts R50.reg = true := by decide +kernel
#time theorem pair50 : SideMask6.paired R50.reg R49.P R49.M R50.P R50.M = true := by decide +kernel
#time theorem reg51 : valid R51.reg = true := by decide +kernel
#time theorem rows51 : SideMask6.accepts R51.reg = true := by decide +kernel
#time theorem pair51 : SideMask6.paired R51.reg R50.P R50.M R51.P R51.M = true := by decide +kernel
#time theorem reg52 : valid R52.reg = true := by decide +kernel
#time theorem rows52 : replay 8 params R52.reg R52.source := by decide +kernel
#time theorem pos52 : Weight.positive R52.source = true := by decide +kernel
#time theorem lo52 : Weight.lo R52.reg Weight.Disk3.reg R51.P R52.P = true := by decide +kernel
#time theorem hi52 : Weight.hi R52.reg Weight.Disk3.reg R51.M R52.M = true := by decide +kernel
#time theorem reg53 : valid R53.reg = true := by decide +kernel
#time theorem rows53 : SideMask6.accepts R53.reg = true := by decide +kernel
#time theorem pair53 : SideMask6.paired R53.reg P M R53.P R53.M = true := by decide +kernel
#time theorem reg54 : valid R54.reg = true := by decide +kernel
#time theorem rows54 : replay 8 params R54.reg R54.source := by decide +kernel
#time theorem pos54 : Weight.positive R54.source = true := by decide +kernel
#time theorem lo54 : Weight.lo R54.reg Weight.E00.reg R53.P R54.P = true := by decide +kernel
#time theorem hi54 : Weight.hi R54.reg Weight.E00.reg R53.M R54.M = true := by decide +kernel
#time theorem reg55 : valid R55.reg = true := by decide +kernel
#time theorem rows55 : SideMask6.accepts R55.reg = true := by decide +kernel
#time theorem pair55 : SideMask6.paired R55.reg P M R55.P R55.M = true := by decide +kernel
#time theorem reg56 : valid R56.reg = true := by decide +kernel
#time theorem rows56 : SideMask6.accepts R56.reg = true := by decide +kernel
#time theorem pair56 : SideMask6.paired R56.reg R55.P R55.M R56.P R56.M = true := by decide +kernel
#time theorem reg57 : valid R57.reg = true := by decide +kernel
#time theorem rows57 : SideMask6.accepts R57.reg = true := by decide +kernel
#time theorem pair57 : SideMask6.paired R57.reg R56.P R56.M R57.P R57.M = true := by decide +kernel
#time theorem reg58 : valid R58.reg = true := by decide +kernel
#time theorem rows58 : SideMask6.accepts R58.reg = true := by decide +kernel
#time theorem pair58 : SideMask6.paired R58.reg R57.P R57.M R58.P R58.M = true := by decide +kernel
#time theorem reg59 : valid R59.reg = true := by decide +kernel
#time theorem rows59 : replay 8 params R59.reg R59.source := by decide +kernel
#time theorem pos59 : Weight.positive R59.source = true := by decide +kernel
#time theorem lo59 : Weight.lo R59.reg Weight.Disk3.reg R58.P R59.P = true := by decide +kernel
#time theorem hi59 : Weight.hi R59.reg Weight.Disk3.reg R58.M R59.M = true := by decide +kernel
#time theorem reg60 : valid R60.reg = true := by decide +kernel
#time theorem rows60 : SideMask6.accepts R60.reg = true := by decide +kernel
#time theorem pair60 : SideMask6.paired R60.reg P M R60.P R60.M = true := by decide +kernel
#time theorem reg61 : valid R61.reg = true := by decide +kernel
#time theorem rows61 : SideMask6.accepts R61.reg = true := by decide +kernel
#time theorem pair61 : SideMask6.paired R61.reg R60.P R60.M R61.P R61.M = true := by decide +kernel
#time theorem reg62 : valid R62.reg = true := by decide +kernel
#time theorem rows62 : SideMask6.accepts R62.reg = true := by decide +kernel
#time theorem pair62 : SideMask6.paired R62.reg R61.P R61.M R62.P R62.M = true := by decide +kernel
#time theorem reg63 : valid R63.reg = true := by decide +kernel
#time theorem rows63 : SideMask6.accepts R63.reg = true := by decide +kernel
#time theorem pair63 : SideMask6.paired R63.reg R62.P R62.M R63.P R63.M = true := by decide +kernel
#time theorem reg64 : valid R64.reg = true := by decide +kernel
#time theorem rows64 : replay 8 params R64.reg R64.source := by decide +kernel
#time theorem pos64 : Weight.positive R64.source = true := by decide +kernel
#time theorem lo64 : Weight.lo R64.reg Weight.E00.reg R63.P R64.P = true := by decide +kernel
#time theorem hi64 : Weight.hi R64.reg Weight.E00.reg R63.M R64.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#time theorem ellReplay : replay 8 params Weight.E00.reg Weight.E00.source := by decide +kernel
#time theorem capReplay : replay 8 params Weight.E00.shellJet (Tilt.bank 24830280) := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.T00
