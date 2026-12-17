import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLR19
namespace Thomson.PackedShell.R19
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 19) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 23152559 false Broad19.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 23152559 true jet) := by decide +kernel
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
#time theorem rows9 : SideMask6.accepts R9.reg = true := by decide +kernel
#time theorem pair9 : SideMask6.paired R9.reg P M R9.P R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : SideMask6.accepts R10.reg = true := by decide +kernel
#time theorem pair10 : SideMask6.paired R10.reg R9.P R9.M R10.P R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : replay 8 params R11.reg R11.source := by decide +kernel
#time theorem pos11 : Weight.positive R11.source = true := by decide +kernel
#time theorem lo11 : Weight.lo R11.reg Weight.Disk3.reg R10.P R11.P = true := by decide +kernel
#time theorem hi11 : Weight.hi R11.reg Weight.Disk3.reg R10.M R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : SideMask6.accepts R12.reg = true := by decide +kernel
#time theorem pair12 : SideMask6.paired R12.reg P M R12.P R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : SideMask6.accepts R13.reg = true := by decide +kernel
#time theorem pair13 : SideMask6.paired R13.reg R12.P R12.M R13.P R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : SideMask6.accepts R14.reg = true := by decide +kernel
#time theorem pair14 : SideMask6.paired R14.reg R13.P R13.M R14.P R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : SideMask6.accepts R15.reg = true := by decide +kernel
#time theorem pair15 : SideMask6.paired R15.reg R14.P R14.M R15.P R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : replay 8 params R16.reg R16.source := by decide +kernel
#time theorem pos16 : Weight.positive R16.source = true := by decide +kernel
#time theorem lo16 : Weight.lo R16.reg Weight.Disk3.reg R15.P R16.P = true := by decide +kernel
#time theorem hi16 : Weight.hi R16.reg Weight.Disk3.reg R15.M R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : SideMask6.accepts R17.reg = true := by decide +kernel
#time theorem pair17 : SideMask6.paired R17.reg P M R17.P R17.M = true := by decide +kernel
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
#time theorem pair23 : SideMask6.paired R23.reg R22.P R22.M R23.P R23.M = true := by decide +kernel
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
#time theorem rows27 : replay 8 params R27.reg R27.source := by decide +kernel
#time theorem pos27 : Weight.positive R27.source = true := by decide +kernel
#time theorem lo27 : Weight.lo R27.reg Weight.Disk3.reg R26.P R27.P = true := by decide +kernel
#time theorem hi27 : Weight.hi R27.reg Weight.Disk3.reg R26.M R27.M = true := by decide +kernel
#time theorem reg28 : valid R28.reg = true := by decide +kernel
#time theorem rows28 : SideMask6.accepts R28.reg = true := by decide +kernel
#time theorem pair28 : SideMask6.paired R28.reg P M R28.P R28.M = true := by decide +kernel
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
#time theorem rows34 : replay 8 params R34.reg R34.source := by decide +kernel
#time theorem pos34 : Weight.positive R34.source = true := by decide +kernel
#time theorem lo34 : Weight.lo R34.reg Weight.Disk3.reg R33.P R34.P = true := by decide +kernel
#time theorem hi34 : Weight.hi R34.reg Weight.Disk3.reg R33.M R34.M = true := by decide +kernel
#time theorem reg35 : valid R35.reg = true := by decide +kernel
#time theorem rows35 : SideMask6.accepts R35.reg = true := by decide +kernel
#time theorem pair35 : SideMask6.paired R35.reg P M R35.P R35.M = true := by decide +kernel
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
#time theorem rows41 : SideMask6.accepts R41.reg = true := by decide +kernel
#time theorem pair41 : SideMask6.paired R41.reg R40.P R40.M R41.P R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : SideMask6.accepts R42.reg = true := by decide +kernel
#time theorem pair42 : SideMask6.paired R42.reg R41.P R41.M R42.P R42.M = true := by decide +kernel
#time theorem reg43 : valid R43.reg = true := by decide +kernel
#time theorem rows43 : replay 8 params R43.reg R43.source := by decide +kernel
#time theorem pos43 : Weight.positive R43.source = true := by decide +kernel
#time theorem lo43 : Weight.lo R43.reg Weight.Disk3.reg R42.P R43.P = true := by decide +kernel
#time theorem hi43 : Weight.hi R43.reg Weight.Disk3.reg R42.M R43.M = true := by decide +kernel
#time theorem reg44 : valid R44.reg = true := by decide +kernel
#time theorem rows44 : SideMask6.accepts R44.reg = true := by decide +kernel
#time theorem pair44 : SideMask6.paired R44.reg P M R44.P R44.M = true := by decide +kernel
#time theorem reg45 : valid R45.reg = true := by decide +kernel
#time theorem rows45 : SideMask6.accepts R45.reg = true := by decide +kernel
#time theorem pair45 : SideMask6.paired R45.reg R44.P R44.M R45.P R45.M = true := by decide +kernel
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
#time theorem rows52 : SideMask6.accepts R52.reg = true := by decide +kernel
#time theorem pair52 : SideMask6.paired R52.reg R51.P R51.M R52.P R52.M = true := by decide +kernel
#time theorem reg53 : valid R53.reg = true := by decide +kernel
#time theorem rows53 : SideMask6.accepts R53.reg = true := by decide +kernel
#time theorem pair53 : SideMask6.paired R53.reg R52.P R52.M R53.P R53.M = true := by decide +kernel
#time theorem reg54 : valid R54.reg = true := by decide +kernel
#time theorem rows54 : SideMask6.accepts R54.reg = true := by decide +kernel
#time theorem pair54 : SideMask6.paired R54.reg R53.P R53.M R54.P R54.M = true := by decide +kernel
#time theorem reg55 : valid R55.reg = true := by decide +kernel
#time theorem rows55 : SideMask6.accepts R55.reg = true := by decide +kernel
#time theorem pair55 : SideMask6.paired R55.reg R54.P R54.M R55.P R55.M = true := by decide +kernel
#time theorem reg56 : valid R56.reg = true := by decide +kernel
#time theorem rows56 : replay 8 params R56.reg R56.source := by decide +kernel
#time theorem pos56 : Weight.positive R56.source = true := by decide +kernel
#time theorem lo56 : Weight.lo R56.reg Weight.Disk3.reg R55.P R56.P = true := by decide +kernel
#time theorem hi56 : Weight.hi R56.reg Weight.Disk3.reg R55.M R56.M = true := by decide +kernel
#time theorem reg57 : valid R57.reg = true := by decide +kernel
#time theorem rows57 : SideMask6.accepts R57.reg = true := by decide +kernel
#time theorem pair57 : SideMask6.paired R57.reg P M R57.P R57.M = true := by decide +kernel
#time theorem reg58 : valid R58.reg = true := by decide +kernel
#time theorem rows58 : SideMask6.accepts R58.reg = true := by decide +kernel
#time theorem pair58 : SideMask6.paired R58.reg R57.P R57.M R58.P R58.M = true := by decide +kernel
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
#time theorem rows65 : SideMask6.accepts R65.reg = true := by decide +kernel
#time theorem pair65 : SideMask6.paired R65.reg R64.P R64.M R65.P R65.M = true := by decide +kernel
#time theorem reg66 : valid R66.reg = true := by decide +kernel
#time theorem rows66 : SideMask6.accepts R66.reg = true := by decide +kernel
#time theorem pair66 : SideMask6.paired R66.reg R65.P R65.M R66.P R66.M = true := by decide +kernel
#time theorem reg67 : valid R67.reg = true := by decide +kernel
#time theorem rows67 : SideMask6.accepts R67.reg = true := by decide +kernel
#time theorem pair67 : SideMask6.paired R67.reg P M R67.P R67.M = true := by decide +kernel
#time theorem reg68 : valid R68.reg = true := by decide +kernel
#time theorem rows68 : SideMask6.accepts R68.reg = true := by decide +kernel
#time theorem pair68 : SideMask6.paired R68.reg R67.P R67.M R68.P R68.M = true := by decide +kernel
#time theorem reg69 : valid R69.reg = true := by decide +kernel
#time theorem rows69 : replay 8 params R69.reg R69.source := by decide +kernel
#time theorem pos69 : Weight.positive R69.source = true := by decide +kernel
#time theorem lo69 : Weight.lo R69.reg Weight.Disk3.reg R68.P R69.P = true := by decide +kernel
#time theorem hi69 : Weight.hi R69.reg Weight.Disk3.reg R68.M R69.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.R19
