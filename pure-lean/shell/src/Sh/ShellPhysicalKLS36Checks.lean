import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLS36
namespace Thomson.PackedShell.S36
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 36) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad36.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 24830280 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : SideMask6.accepts R0.reg = true := by decide +kernel
#time theorem pair0 : SideMask6.paired R0.reg P M R0.P R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : SideMask6.accepts R1.reg = true := by decide +kernel
#time theorem pair1 : SideMask6.paired R1.reg R0.P R0.M R1.P R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : SideMask6.accepts R2.reg = true := by decide +kernel
#time theorem pair2 : SideMask6.paired R2.reg R1.P R1.M R2.P R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : replay 8 params R3.reg R3.source := by decide +kernel
#time theorem pos3 : Weight.positive R3.source = true := by decide +kernel
#time theorem lo3 : Weight.lo R3.reg Weight.Disk3.reg R2.P R3.P = true := by decide +kernel
#time theorem hi3 : Weight.hi R3.reg Weight.Disk3.reg R2.M R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : SideMask6.accepts R4.reg = true := by decide +kernel
#time theorem pair4 : SideMask6.paired R4.reg P M R4.P R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : SideMask6.accepts R5.reg = true := by decide +kernel
#time theorem pair5 : SideMask6.paired R5.reg R4.P R4.M R5.P R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : replay 8 params R6.reg R6.source := by decide +kernel
#time theorem pos6 : Weight.positive R6.source = true := by decide +kernel
#time theorem lo6 : Weight.lo R6.reg Weight.Disk3.reg R5.P R6.P = true := by decide +kernel
#time theorem hi6 : Weight.hi R6.reg Weight.Disk3.reg R5.M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : SideMask6.accepts R7.reg = true := by decide +kernel
#time theorem pair7 : SideMask6.paired R7.reg P M R7.P R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : SideMask6.accepts R8.reg = true := by decide +kernel
#time theorem pair8 : SideMask6.paired R8.reg R7.P R7.M R8.P R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : replay 8 params R9.reg R9.source := by decide +kernel
#time theorem pos9 : Weight.positive R9.source = true := by decide +kernel
#time theorem lo9 : Weight.lo R9.reg Weight.Disk3.reg R8.P R9.P = true := by decide +kernel
#time theorem hi9 : Weight.hi R9.reg Weight.Disk3.reg R8.M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : SideMask6.accepts R10.reg = true := by decide +kernel
#time theorem pair10 : SideMask6.paired R10.reg P M R10.P R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : SideMask6.accepts R11.reg = true := by decide +kernel
#time theorem pair11 : SideMask6.paired R11.reg R10.P R10.M R11.P R11.M = true := by decide +kernel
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
#time theorem rows21 : SideMask6.accepts R21.reg = true := by decide +kernel
#time theorem pair21 : SideMask6.paired R21.reg R20.P R20.M R21.P R21.M = true := by decide +kernel
#time theorem reg22 : valid R22.reg = true := by decide +kernel
#time theorem rows22 : SideMask6.accepts R22.reg = true := by decide +kernel
#time theorem pair22 : SideMask6.paired R22.reg R21.P R21.M R22.P R22.M = true := by decide +kernel
#time theorem reg23 : valid R23.reg = true := by decide +kernel
#time theorem rows23 : SideMask6.accepts R23.reg = true := by decide +kernel
#time theorem pair23 : SideMask6.paired R23.reg P M R23.P R23.M = true := by decide +kernel
#time theorem reg24 : valid R24.reg = true := by decide +kernel
#time theorem rows24 : SideMask6.accepts R24.reg = true := by decide +kernel
#time theorem pair24 : SideMask6.paired R24.reg R23.P R23.M R24.P R24.M = true := by decide +kernel
#time theorem reg25 : valid R25.reg = true := by decide +kernel
#time theorem rows25 : SideMask6.accepts R25.reg = true := by decide +kernel
#time theorem pair25 : SideMask6.paired R25.reg R24.P R24.M R25.P R25.M = true := by decide +kernel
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
#time theorem rows29 : SideMask6.accepts R29.reg = true := by decide +kernel
#time theorem pair29 : SideMask6.paired R29.reg R28.P R28.M R29.P R29.M = true := by decide +kernel
#time theorem reg30 : valid R30.reg = true := by decide +kernel
#time theorem rows30 : replay 8 params R30.reg R30.source := by decide +kernel
#time theorem pos30 : Weight.positive R30.source = true := by decide +kernel
#time theorem lo30 : Weight.lo R30.reg Weight.Disk3.reg R29.P R30.P = true := by decide +kernel
#time theorem hi30 : Weight.hi R30.reg Weight.Disk3.reg R29.M R30.M = true := by decide +kernel
#time theorem reg31 : valid R31.reg = true := by decide +kernel
#time theorem rows31 : SideMask6.accepts R31.reg = true := by decide +kernel
#time theorem pair31 : SideMask6.paired R31.reg P M R31.P R31.M = true := by decide +kernel
#time theorem reg32 : valid R32.reg = true := by decide +kernel
#time theorem rows32 : SideMask6.accepts R32.reg = true := by decide +kernel
#time theorem pair32 : SideMask6.paired R32.reg R31.P R31.M R32.P R32.M = true := by decide +kernel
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
#time theorem rows36 : replay 8 params R36.reg R36.source := by decide +kernel
#time theorem pos36 : Weight.positive R36.source = true := by decide +kernel
#time theorem lo36 : Weight.lo R36.reg Weight.Disk3.reg R35.P R36.P = true := by decide +kernel
#time theorem hi36 : Weight.hi R36.reg Weight.Disk3.reg R35.M R36.M = true := by decide +kernel
#time theorem reg37 : valid R37.reg = true := by decide +kernel
#time theorem rows37 : SideMask6.accepts R37.reg = true := by decide +kernel
#time theorem pair37 : SideMask6.paired R37.reg P M R37.P R37.M = true := by decide +kernel
#time theorem reg38 : valid R38.reg = true := by decide +kernel
#time theorem rows38 : SideMask6.accepts R38.reg = true := by decide +kernel
#time theorem pair38 : SideMask6.paired R38.reg R37.P R37.M R38.P R38.M = true := by decide +kernel
#time theorem reg39 : valid R39.reg = true := by decide +kernel
#time theorem rows39 : replay 8 params R39.reg R39.source := by decide +kernel
#time theorem pos39 : Weight.positive R39.source = true := by decide +kernel
#time theorem lo39 : Weight.lo R39.reg Weight.Disk3.reg R38.P R39.P = true := by decide +kernel
#time theorem hi39 : Weight.hi R39.reg Weight.Disk3.reg R38.M R39.M = true := by decide +kernel
#time theorem reg40 : valid R40.reg = true := by decide +kernel
#time theorem rows40 : SideMask6.accepts R40.reg = true := by decide +kernel
#time theorem pair40 : SideMask6.paired R40.reg P M R40.P R40.M = true := by decide +kernel
#time theorem reg41 : valid R41.reg = true := by decide +kernel
#time theorem rows41 : replay 8 params R41.reg R41.source := by decide +kernel
#time theorem pos41 : Weight.positive R41.source = true := by decide +kernel
#time theorem lo41 : Weight.lo R41.reg Weight.Disk3.reg R40.P R41.P = true := by decide +kernel
#time theorem hi41 : Weight.hi R41.reg Weight.Disk3.reg R40.M R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : SideMask6.accepts R42.reg = true := by decide +kernel
#time theorem pair42 : SideMask6.paired R42.reg P M R42.P R42.M = true := by decide +kernel
#time theorem reg43 : valid R43.reg = true := by decide +kernel
#time theorem rows43 : SideMask6.accepts R43.reg = true := by decide +kernel
#time theorem pair43 : SideMask6.paired R43.reg R42.P R42.M R43.P R43.M = true := by decide +kernel
#time theorem reg44 : valid R44.reg = true := by decide +kernel
#time theorem rows44 : SideMask6.accepts R44.reg = true := by decide +kernel
#time theorem pair44 : SideMask6.paired R44.reg R43.P R43.M R44.P R44.M = true := by decide +kernel
#time theorem reg45 : valid R45.reg = true := by decide +kernel
#time theorem rows45 : SideMask6.accepts R45.reg = true := by decide +kernel
#time theorem pair45 : SideMask6.paired R45.reg R44.P R44.M R45.P R45.M = true := by decide +kernel
#time theorem reg46 : valid R46.reg = true := by decide +kernel
#time theorem rows46 : SideMask6.accepts R46.reg = true := by decide +kernel
#time theorem pair46 : SideMask6.paired R46.reg R45.P R45.M R46.P R46.M = true := by decide +kernel
#time theorem reg47 : valid R47.reg = true := by decide +kernel
#time theorem rows47 : replay 8 params R47.reg R47.source := by decide +kernel
#time theorem pos47 : Weight.positive R47.source = true := by decide +kernel
#time theorem lo47 : Weight.lo R47.reg Weight.Disk3.reg R46.P R47.P = true := by decide +kernel
#time theorem hi47 : Weight.hi R47.reg Weight.Disk3.reg R46.M R47.M = true := by decide +kernel
#time theorem reg48 : valid R48.reg = true := by decide +kernel
#time theorem rows48 : SideMask6.accepts R48.reg = true := by decide +kernel
#time theorem pair48 : SideMask6.paired R48.reg P M R48.P R48.M = true := by decide +kernel
#time theorem reg49 : valid R49.reg = true := by decide +kernel
#time theorem rows49 : SideMask6.accepts R49.reg = true := by decide +kernel
#time theorem pair49 : SideMask6.paired R49.reg R48.P R48.M R49.P R49.M = true := by decide +kernel
#time theorem reg50 : valid R50.reg = true := by decide +kernel
#time theorem rows50 : replay 8 params R50.reg R50.source := by decide +kernel
#time theorem pos50 : Weight.positive R50.source = true := by decide +kernel
#time theorem lo50 : Weight.lo R50.reg Weight.Disk3.reg R49.P R50.P = true := by decide +kernel
#time theorem hi50 : Weight.hi R50.reg Weight.Disk3.reg R49.M R50.M = true := by decide +kernel
#time theorem reg51 : valid R51.reg = true := by decide +kernel
#time theorem rows51 : SideMask6.accepts R51.reg = true := by decide +kernel
#time theorem pair51 : SideMask6.paired R51.reg P M R51.P R51.M = true := by decide +kernel
#time theorem reg52 : valid R52.reg = true := by decide +kernel
#time theorem rows52 : SideMask6.accepts R52.reg = true := by decide +kernel
#time theorem pair52 : SideMask6.paired R52.reg R51.P R51.M R52.P R52.M = true := by decide +kernel
#time theorem reg53 : valid R53.reg = true := by decide +kernel
#time theorem rows53 : replay 8 params R53.reg R53.source := by decide +kernel
#time theorem pos53 : Weight.positive R53.source = true := by decide +kernel
#time theorem lo53 : Weight.lo R53.reg Weight.Disk3.reg R52.P R53.P = true := by decide +kernel
#time theorem hi53 : Weight.hi R53.reg Weight.Disk3.reg R52.M R53.M = true := by decide +kernel
#time theorem reg54 : valid R54.reg = true := by decide +kernel
#time theorem rows54 : SideMask6.accepts R54.reg = true := by decide +kernel
#time theorem pair54 : SideMask6.paired R54.reg P M R54.P R54.M = true := by decide +kernel
#time theorem reg55 : valid R55.reg = true := by decide +kernel
#time theorem rows55 : SideMask6.accepts R55.reg = true := by decide +kernel
#time theorem pair55 : SideMask6.paired R55.reg R54.P R54.M R55.P R55.M = true := by decide +kernel
#time theorem reg56 : valid R56.reg = true := by decide +kernel
#time theorem rows56 : SideMask6.accepts R56.reg = true := by decide +kernel
#time theorem pair56 : SideMask6.paired R56.reg R55.P R55.M R56.P R56.M = true := by decide +kernel
#time theorem reg57 : valid R57.reg = true := by decide +kernel
#time theorem rows57 : replay 8 params R57.reg R57.source := by decide +kernel
#time theorem pos57 : Weight.positive R57.source = true := by decide +kernel
#time theorem lo57 : Weight.lo R57.reg Weight.Disk3.reg R56.P R57.P = true := by decide +kernel
#time theorem hi57 : Weight.hi R57.reg Weight.Disk3.reg R56.M R57.M = true := by decide +kernel
#time theorem reg58 : valid R58.reg = true := by decide +kernel
#time theorem rows58 : SideMask6.accepts R58.reg = true := by decide +kernel
#time theorem pair58 : SideMask6.paired R58.reg P M R58.P R58.M = true := by decide +kernel
#time theorem reg59 : valid R59.reg = true := by decide +kernel
#time theorem rows59 : SideMask6.accepts R59.reg = true := by decide +kernel
#time theorem pair59 : SideMask6.paired R59.reg R58.P R58.M R59.P R59.M = true := by decide +kernel
#time theorem reg60 : valid R60.reg = true := by decide +kernel
#time theorem rows60 : replay 8 params R60.reg R60.source := by decide +kernel
#time theorem pos60 : Weight.positive R60.source = true := by decide +kernel
#time theorem lo60 : Weight.lo R60.reg Weight.Disk3.reg R59.P R60.P = true := by decide +kernel
#time theorem hi60 : Weight.hi R60.reg Weight.Disk3.reg R59.M R60.M = true := by decide +kernel
#time theorem reg61 : valid R61.reg = true := by decide +kernel
#time theorem rows61 : SideMask6.accepts R61.reg = true := by decide +kernel
#time theorem pair61 : SideMask6.paired R61.reg P M R61.P R61.M = true := by decide +kernel
#time theorem reg62 : valid R62.reg = true := by decide +kernel
#time theorem rows62 : SideMask6.accepts R62.reg = true := by decide +kernel
#time theorem pair62 : SideMask6.paired R62.reg R61.P R61.M R62.P R62.M = true := by decide +kernel
#time theorem reg63 : valid R63.reg = true := by decide +kernel
#time theorem rows63 : replay 8 params R63.reg R63.source := by decide +kernel
#time theorem pos63 : Weight.positive R63.source = true := by decide +kernel
#time theorem lo63 : Weight.lo R63.reg Weight.Disk3.reg R62.P R63.P = true := by decide +kernel
#time theorem hi63 : Weight.hi R63.reg Weight.Disk3.reg R62.M R63.M = true := by decide +kernel
#time theorem reg64 : valid R64.reg = true := by decide +kernel
#time theorem rows64 : SideMask6.accepts R64.reg = true := by decide +kernel
#time theorem pair64 : SideMask6.paired R64.reg P M R64.P R64.M = true := by decide +kernel
#time theorem reg65 : valid R65.reg = true := by decide +kernel
#time theorem rows65 : replay 8 params R65.reg R65.source := by decide +kernel
#time theorem pos65 : Weight.positive R65.source = true := by decide +kernel
#time theorem lo65 : Weight.lo R65.reg Weight.Disk3.reg R64.P R65.P = true := by decide +kernel
#time theorem hi65 : Weight.hi R65.reg Weight.Disk3.reg R64.M R65.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.S36
