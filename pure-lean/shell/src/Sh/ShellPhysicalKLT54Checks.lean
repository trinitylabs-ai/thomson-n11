import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLT54
namespace Thomson.PackedShell.T54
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 54) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad54.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 24830280 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : SideMask6.accepts R0.reg = true := by decide +kernel
#time theorem pair0 : SideMask6.paired R0.reg P M R0.P R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : replay 8 params R1.reg R1.source := by decide +kernel
#time theorem pos1 : Weight.positive R1.source = true := by decide +kernel
#time theorem lo1 : Weight.lo R1.reg Weight.Disk3.reg R0.P R1.P = true := by decide +kernel
#time theorem hi1 : Weight.hi R1.reg Weight.Disk3.reg R0.M R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : SideMask6.accepts R2.reg = true := by decide +kernel
#time theorem pair2 : SideMask6.paired R2.reg P M R2.P R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : SideMask6.accepts R3.reg = true := by decide +kernel
#time theorem pair3 : SideMask6.paired R3.reg R2.P R2.M R3.P R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : SideMask6.accepts R4.reg = true := by decide +kernel
#time theorem pair4 : SideMask6.paired R4.reg R3.P R3.M R4.P R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : SideMask6.accepts R5.reg = true := by decide +kernel
#time theorem pair5 : SideMask6.paired R5.reg P M R5.P R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : SideMask6.accepts R6.reg = true := by decide +kernel
#time theorem pair6 : SideMask6.paired R6.reg R5.P R5.M R6.P R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : replay 8 params R7.reg R7.source := by decide +kernel
#time theorem pos7 : Weight.positive R7.source = true := by decide +kernel
#time theorem lo7 : Weight.lo R7.reg Weight.Disk3.reg R6.P R7.P = true := by decide +kernel
#time theorem hi7 : Weight.hi R7.reg Weight.Disk3.reg R6.M R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : SideMask6.accepts R8.reg = true := by decide +kernel
#time theorem pair8 : SideMask6.paired R8.reg P M R8.P R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : SideMask6.accepts R9.reg = true := by decide +kernel
#time theorem pair9 : SideMask6.paired R9.reg R8.P R8.M R9.P R9.M = true := by decide +kernel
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
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem pair16 : SideMask6.paired R16.reg P M R16.P R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : SideMask6.accepts R17.reg = true := by decide +kernel
#time theorem pair17 : SideMask6.paired R17.reg R16.P R16.M R17.P R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem pair18 : SideMask6.paired R18.reg R17.P R17.M R18.P R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 8 params R19.reg R19.source := by decide +kernel
#time theorem pos19 : Weight.positive R19.source = true := by decide +kernel
#time theorem lo19 : Weight.lo R19.reg Weight.E54.reg R18.P R19.P = true := by decide +kernel
#time theorem hi19 : Weight.hi R19.reg Weight.E54.reg R18.M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 8 params R20.reg R20.source := by decide +kernel
#time theorem pos20 : Weight.positive R20.source = true := by decide +kernel
#time theorem lo20 : Weight.lo R20.reg Weight.E54.A5.reg R19.P R20.P = true := by decide +kernel
#time theorem hi20 : Weight.hi R20.reg Weight.E54.A5.reg R19.M R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : SideMask6.accepts R21.reg = true := by decide +kernel
#time theorem pair21 : SideMask6.paired R21.reg P M R21.P R21.M = true := by decide +kernel
#time theorem reg22 : valid R22.reg = true := by decide +kernel
#time theorem rows22 : SideMask6.accepts R22.reg = true := by decide +kernel
#time theorem pair22 : SideMask6.paired R22.reg R21.P R21.M R22.P R22.M = true := by decide +kernel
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
#time theorem rows29 : SideMask6.accepts R29.reg = true := by decide +kernel
#time theorem pair29 : SideMask6.paired R29.reg R28.P R28.M R29.P R29.M = true := by decide +kernel
#time theorem reg30 : valid R30.reg = true := by decide +kernel
#time theorem rows30 : SideMask6.accepts R30.reg = true := by decide +kernel
#time theorem pair30 : SideMask6.paired R30.reg R29.P R29.M R30.P R30.M = true := by decide +kernel
#time theorem reg31 : valid R31.reg = true := by decide +kernel
#time theorem rows31 : SideMask6.accepts R31.reg = true := by decide +kernel
#time theorem pair31 : SideMask6.paired R31.reg R30.P R30.M R31.P R31.M = true := by decide +kernel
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
#time theorem rows36 : SideMask6.accepts R36.reg = true := by decide +kernel
#time theorem pair36 : SideMask6.paired R36.reg R35.P R35.M R36.P R36.M = true := by decide +kernel
#time theorem reg37 : valid R37.reg = true := by decide +kernel
#time theorem rows37 : SideMask6.accepts R37.reg = true := by decide +kernel
#time theorem pair37 : SideMask6.paired R37.reg R36.P R36.M R37.P R37.M = true := by decide +kernel
#time theorem reg38 : valid R38.reg = true := by decide +kernel
#time theorem rows38 : SideMask6.accepts R38.reg = true := by decide +kernel
#time theorem pair38 : SideMask6.paired R38.reg R37.P R37.M R38.P R38.M = true := by decide +kernel
#time theorem reg39 : valid R39.reg = true := by decide +kernel
#time theorem rows39 : SideMask6.accepts R39.reg = true := by decide +kernel
#time theorem pair39 : SideMask6.paired R39.reg R38.P R38.M R39.P R39.M = true := by decide +kernel
#time theorem reg40 : valid R40.reg = true := by decide +kernel
#time theorem rows40 : replay 8 params R40.reg R40.source := by decide +kernel
#time theorem pos40 : Weight.positive R40.source = true := by decide +kernel
#time theorem lo40 : Weight.lo R40.reg Weight.E54.reg R39.P R40.P = true := by decide +kernel
#time theorem hi40 : Weight.hi R40.reg Weight.E54.reg R39.M R40.M = true := by decide +kernel
#time theorem reg41 : valid R41.reg = true := by decide +kernel
#time theorem rows41 : replay 8 params R41.reg R41.source := by decide +kernel
#time theorem pos41 : Weight.positive R41.source = true := by decide +kernel
#time theorem lo41 : Weight.lo R41.reg Weight.E54.A7.reg R40.P R41.P = true := by decide +kernel
#time theorem hi41 : Weight.hi R41.reg Weight.E54.A7.reg R40.M R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : replay 8 params R42.reg R42.source := by decide +kernel
#time theorem pos42 : Weight.positive R42.source = true := by decide +kernel
#time theorem lo42 : Weight.lo R42.reg Weight.E54.A23.reg R41.P R42.P = true := by decide +kernel
#time theorem hi42 : Weight.hi R42.reg Weight.E54.A23.reg R41.M R42.M = true := by decide +kernel
#time theorem reg43 : valid R43.reg = true := by decide +kernel
#time theorem rows43 : replay 8 params R43.reg R43.source := by decide +kernel
#time theorem pos43 : Weight.positive R43.source = true := by decide +kernel
#time theorem lo43 : Weight.lo R43.reg Weight.E54.A39.reg R42.P R43.P = true := by decide +kernel
#time theorem hi43 : Weight.hi R43.reg Weight.E54.A39.reg R42.M R43.M = true := by decide +kernel
#time theorem reg44 : valid R44.reg = true := by decide +kernel
#time theorem rows44 : replay 8 params R44.reg R44.source := by decide +kernel
#time theorem pos44 : Weight.positive R44.source = true := by decide +kernel
#time theorem lo44 : Weight.lo R44.reg Weight.E54.A39.reg R43.P R44.P = true := by decide +kernel
#time theorem hi44 : Weight.hi R44.reg Weight.E54.A39.reg R43.M R44.M = true := by decide +kernel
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
#time theorem rows48 : SideMask6.accepts R48.reg = true := by decide +kernel
#time theorem pair48 : SideMask6.paired R48.reg R47.P R47.M R48.P R48.M = true := by decide +kernel
#time theorem reg49 : valid R49.reg = true := by decide +kernel
#time theorem rows49 : SideMask6.accepts R49.reg = true := by decide +kernel
#time theorem pair49 : SideMask6.paired R49.reg R48.P R48.M R49.P R49.M = true := by decide +kernel
#time theorem reg50 : valid R50.reg = true := by decide +kernel
#time theorem rows50 : SideMask6.accepts R50.reg = true := by decide +kernel
#time theorem pair50 : SideMask6.paired R50.reg R49.P R49.M R50.P R50.M = true := by decide +kernel
#time theorem reg51 : valid R51.reg = true := by decide +kernel
#time theorem rows51 : replay 8 params R51.reg R51.source := by decide +kernel
#time theorem pos51 : Weight.positive R51.source = true := by decide +kernel
#time theorem lo51 : Weight.lo R51.reg Weight.Disk3.reg R50.P R51.P = true := by decide +kernel
#time theorem hi51 : Weight.hi R51.reg Weight.Disk3.reg R50.M R51.M = true := by decide +kernel
#time theorem reg52 : valid R52.reg = true := by decide +kernel
#time theorem rows52 : SideMask6.accepts R52.reg = true := by decide +kernel
#time theorem pair52 : SideMask6.paired R52.reg P M R52.P R52.M = true := by decide +kernel
#time theorem reg53 : valid R53.reg = true := by decide +kernel
#time theorem rows53 : SideMask6.accepts R53.reg = true := by decide +kernel
#time theorem pair53 : SideMask6.paired R53.reg R52.P R52.M R53.P R53.M = true := by decide +kernel
#time theorem reg54 : valid R54.reg = true := by decide +kernel
#time theorem rows54 : replay 8 params R54.reg R54.source := by decide +kernel
#time theorem pos54 : Weight.positive R54.source = true := by decide +kernel
#time theorem lo54 : Weight.lo R54.reg Weight.Disk3.reg R53.P R54.P = true := by decide +kernel
#time theorem hi54 : Weight.hi R54.reg Weight.Disk3.reg R53.M R54.M = true := by decide +kernel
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
#time theorem pair62 : SideMask6.paired R62.reg P M R62.P R62.M = true := by decide +kernel
#time theorem reg63 : valid R63.reg = true := by decide +kernel
#time theorem rows63 : SideMask6.accepts R63.reg = true := by decide +kernel
#time theorem pair63 : SideMask6.paired R63.reg R62.P R62.M R63.P R63.M = true := by decide +kernel
#time theorem reg64 : valid R64.reg = true := by decide +kernel
#time theorem rows64 : replay 8 params R64.reg R64.source := by decide +kernel
#time theorem pos64 : Weight.positive R64.source = true := by decide +kernel
#time theorem lo64 : Weight.lo R64.reg Weight.Disk3.reg R63.P R64.P = true := by decide +kernel
#time theorem hi64 : Weight.hi R64.reg Weight.Disk3.reg R63.M R64.M = true := by decide +kernel
#time theorem reg65 : valid R65.reg = true := by decide +kernel
#time theorem rows65 : SideMask6.accepts R65.reg = true := by decide +kernel
#time theorem pair65 : SideMask6.paired R65.reg P M R65.P R65.M = true := by decide +kernel
#time theorem reg66 : valid R66.reg = true := by decide +kernel
#time theorem rows66 : SideMask6.accepts R66.reg = true := by decide +kernel
#time theorem pair66 : SideMask6.paired R66.reg R65.P R65.M R66.P R66.M = true := by decide +kernel
#time theorem reg67 : valid R67.reg = true := by decide +kernel
#time theorem rows67 : SideMask6.accepts R67.reg = true := by decide +kernel
#time theorem pair67 : SideMask6.paired R67.reg R66.P R66.M R67.P R67.M = true := by decide +kernel
#time theorem reg68 : valid R68.reg = true := by decide +kernel
#time theorem rows68 : SideMask6.accepts R68.reg = true := by decide +kernel
#time theorem pair68 : SideMask6.paired R68.reg R67.P R67.M R68.P R68.M = true := by decide +kernel
#time theorem reg69 : valid R69.reg = true := by decide +kernel
#time theorem rows69 : SideMask6.accepts R69.reg = true := by decide +kernel
#time theorem pair69 : SideMask6.paired R69.reg R68.P R68.M R69.P R69.M = true := by decide +kernel
#time theorem reg70 : valid R70.reg = true := by decide +kernel
#time theorem rows70 : SideMask6.accepts R70.reg = true := by decide +kernel
#time theorem pair70 : SideMask6.paired R70.reg R69.P R69.M R70.P R70.M = true := by decide +kernel
#time theorem reg71 : valid R71.reg = true := by decide +kernel
#time theorem rows71 : SideMask6.accepts R71.reg = true := by decide +kernel
#time theorem pair71 : SideMask6.paired R71.reg R70.P R70.M R71.P R71.M = true := by decide +kernel
#time theorem reg72 : valid R72.reg = true := by decide +kernel
#time theorem rows72 : SideMask6.accepts R72.reg = true := by decide +kernel
#time theorem pair72 : SideMask6.paired R72.reg R71.P R71.M R72.P R72.M = true := by decide +kernel
#time theorem reg73 : valid R73.reg = true := by decide +kernel
#time theorem rows73 : SideMask6.accepts R73.reg = true := by decide +kernel
#time theorem pair73 : SideMask6.paired R73.reg R72.P R72.M R73.P R73.M = true := by decide +kernel
#time theorem reg74 : valid R74.reg = true := by decide +kernel
#time theorem rows74 : SideMask6.accepts R74.reg = true := by decide +kernel
#time theorem pair74 : SideMask6.paired R74.reg R73.P R73.M R74.P R74.M = true := by decide +kernel
#time theorem reg75 : valid R75.reg = true := by decide +kernel
#time theorem rows75 : SideMask6.accepts R75.reg = true := by decide +kernel
#time theorem pair75 : SideMask6.paired R75.reg R74.P R74.M R75.P R75.M = true := by decide +kernel
#time theorem reg76 : valid R76.reg = true := by decide +kernel
#time theorem rows76 : SideMask6.accepts R76.reg = true := by decide +kernel
#time theorem pair76 : SideMask6.paired R76.reg R75.P R75.M R76.P R76.M = true := by decide +kernel
#time theorem reg77 : valid R77.reg = true := by decide +kernel
#time theorem rows77 : SideMask6.accepts R77.reg = true := by decide +kernel
#time theorem pair77 : SideMask6.paired R77.reg R76.P R76.M R77.P R77.M = true := by decide +kernel
#time theorem reg78 : valid R78.reg = true := by decide +kernel
#time theorem rows78 : SideMask6.accepts R78.reg = true := by decide +kernel
#time theorem pair78 : SideMask6.paired R78.reg R77.P R77.M R78.P R78.M = true := by decide +kernel
#time theorem reg79 : valid R79.reg = true := by decide +kernel
#time theorem rows79 : SideMask6.accepts R79.reg = true := by decide +kernel
#time theorem pair79 : SideMask6.paired R79.reg R78.P R78.M R79.P R79.M = true := by decide +kernel
#time theorem reg80 : valid R80.reg = true := by decide +kernel
#time theorem rows80 : SideMask6.accepts R80.reg = true := by decide +kernel
#time theorem pair80 : SideMask6.paired R80.reg R79.P R79.M R80.P R80.M = true := by decide +kernel
#time theorem reg81 : valid R81.reg = true := by decide +kernel
#time theorem rows81 : replay 8 params R81.reg R81.source := by decide +kernel
#time theorem pos81 : Weight.positive R81.source = true := by decide +kernel
#time theorem lo81 : Weight.lo R81.reg Weight.E54.reg R80.P R81.P = true := by decide +kernel
#time theorem hi81 : Weight.hi R81.reg Weight.E54.reg R80.M R81.M = true := by decide +kernel
#time theorem reg82 : valid R82.reg = true := by decide +kernel
#time theorem rows82 : replay 8 params R82.reg R82.source := by decide +kernel
#time theorem pos82 : Weight.positive R82.source = true := by decide +kernel
#time theorem lo82 : Weight.lo R82.reg Weight.E54.A13.reg R81.P R82.P = true := by decide +kernel
#time theorem hi82 : Weight.hi R82.reg Weight.E54.A13.reg R81.M R82.M = true := by decide +kernel
#time theorem reg83 : valid R83.reg = true := by decide +kernel
#time theorem rows83 : replay 8 params R83.reg R83.source := by decide +kernel
#time theorem pos83 : Weight.positive R83.source = true := by decide +kernel
#time theorem lo83 : Weight.lo R83.reg Weight.E54.A13.reg R82.P R83.P = true := by decide +kernel
#time theorem hi83 : Weight.hi R83.reg Weight.E54.A13.reg R82.M R83.M = true := by decide +kernel
#time theorem reg84 : valid R84.reg = true := by decide +kernel
#time theorem rows84 : replay 8 params R84.reg R84.source := by decide +kernel
#time theorem pos84 : Weight.positive R84.source = true := by decide +kernel
#time theorem lo84 : Weight.lo R84.reg Weight.E54.A29.reg R83.P R84.P = true := by decide +kernel
#time theorem hi84 : Weight.hi R84.reg Weight.E54.A29.reg R83.M R84.M = true := by decide +kernel
#time theorem reg85 : valid R85.reg = true := by decide +kernel
#time theorem rows85 : replay 8 params R85.reg R85.source := by decide +kernel
#time theorem pos85 : Weight.positive R85.source = true := by decide +kernel
#time theorem lo85 : Weight.lo R85.reg Weight.E54.A29.reg R84.P R85.P = true := by decide +kernel
#time theorem hi85 : Weight.hi R85.reg Weight.E54.A29.reg R84.M R85.M = true := by decide +kernel
#time theorem reg86 : valid R86.reg = true := by decide +kernel
#time theorem rows86 : replay 8 params R86.reg R86.source := by decide +kernel
#time theorem pos86 : Weight.positive R86.source = true := by decide +kernel
#time theorem lo86 : Weight.lo R86.reg Weight.E54.A45.reg R85.P R86.P = true := by decide +kernel
#time theorem hi86 : Weight.hi R86.reg Weight.E54.A45.reg R85.M R86.M = true := by decide +kernel
#time theorem reg87 : valid R87.reg = true := by decide +kernel
#time theorem rows87 : replay 8 params R87.reg R87.source := by decide +kernel
#time theorem pos87 : Weight.positive R87.source = true := by decide +kernel
#time theorem lo87 : Weight.lo R87.reg Weight.E54.A45.reg R86.P R87.P = true := by decide +kernel
#time theorem hi87 : Weight.hi R87.reg Weight.E54.A45.reg R86.M R87.M = true := by decide +kernel
#time theorem reg88 : valid R88.reg = true := by decide +kernel
#time theorem rows88 : replay 8 params R88.reg R88.source := by decide +kernel
#time theorem pos88 : Weight.positive R88.source = true := by decide +kernel
#time theorem lo88 : Weight.lo R88.reg Weight.E54.A61.reg R87.P R88.P = true := by decide +kernel
#time theorem hi88 : Weight.hi R88.reg Weight.E54.A61.reg R87.M R88.M = true := by decide +kernel
#time theorem reg89 : valid R89.reg = true := by decide +kernel
#time theorem rows89 : replay 8 params R89.reg R89.source := by decide +kernel
#time theorem pos89 : Weight.positive R89.source = true := by decide +kernel
#time theorem lo89 : Weight.lo R89.reg Weight.E54.A61.reg R88.P R89.P = true := by decide +kernel
#time theorem hi89 : Weight.hi R89.reg Weight.E54.A61.reg R88.M R89.M = true := by decide +kernel
#time theorem reg90 : valid R90.reg = true := by decide +kernel
#time theorem rows90 : SideMask6.accepts R90.reg = true := by decide +kernel
#time theorem pair90 : SideMask6.paired R90.reg P M R90.P R90.M = true := by decide +kernel
#time theorem reg91 : valid R91.reg = true := by decide +kernel
#time theorem rows91 : SideMask6.accepts R91.reg = true := by decide +kernel
#time theorem pair91 : SideMask6.paired R91.reg R90.P R90.M R91.P R91.M = true := by decide +kernel
#time theorem reg92 : valid R92.reg = true := by decide +kernel
#time theorem rows92 : SideMask6.accepts R92.reg = true := by decide +kernel
#time theorem pair92 : SideMask6.paired R92.reg P M R92.P R92.M = true := by decide +kernel
#time theorem reg93 : valid R93.reg = true := by decide +kernel
#time theorem rows93 : SideMask6.accepts R93.reg = true := by decide +kernel
#time theorem pair93 : SideMask6.paired R93.reg R92.P R92.M R93.P R93.M = true := by decide +kernel
#time theorem reg94 : valid R94.reg = true := by decide +kernel
#time theorem rows94 : SideMask6.accepts R94.reg = true := by decide +kernel
#time theorem pair94 : SideMask6.paired R94.reg R93.P R93.M R94.P R94.M = true := by decide +kernel
#time theorem reg95 : valid R95.reg = true := by decide +kernel
#time theorem rows95 : SideMask6.accepts R95.reg = true := by decide +kernel
#time theorem pair95 : SideMask6.paired R95.reg R94.P R94.M R95.P R95.M = true := by decide +kernel
#time theorem reg96 : valid R96.reg = true := by decide +kernel
#time theorem rows96 : SideMask6.accepts R96.reg = true := by decide +kernel
#time theorem pair96 : SideMask6.paired R96.reg R95.P R95.M R96.P R96.M = true := by decide +kernel
#time theorem reg97 : valid R97.reg = true := by decide +kernel
#time theorem rows97 : SideMask6.accepts R97.reg = true := by decide +kernel
#time theorem pair97 : SideMask6.paired R97.reg R96.P R96.M R97.P R97.M = true := by decide +kernel
#time theorem reg98 : valid R98.reg = true := by decide +kernel
#time theorem rows98 : SideMask6.accepts R98.reg = true := by decide +kernel
#time theorem pair98 : SideMask6.paired R98.reg R97.P R97.M R98.P R98.M = true := by decide +kernel
#time theorem reg99 : valid R99.reg = true := by decide +kernel
#time theorem rows99 : replay 8 params R99.reg R99.source := by decide +kernel
#time theorem pos99 : Weight.positive R99.source = true := by decide +kernel
#time theorem lo99 : Weight.lo R99.reg Weight.E54.reg R98.P R99.P = true := by decide +kernel
#time theorem hi99 : Weight.hi R99.reg Weight.E54.reg R98.M R99.M = true := by decide +kernel
#time theorem reg100 : valid R100.reg = true := by decide +kernel
#time theorem rows100 : replay 8 params R100.reg R100.source := by decide +kernel
#time theorem pos100 : Weight.positive R100.source = true := by decide +kernel
#time theorem lo100 : Weight.lo R100.reg Weight.E54.A15.reg R99.P R100.P = true := by decide +kernel
#time theorem hi100 : Weight.hi R100.reg Weight.E54.A15.reg R99.M R100.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#time theorem ellReplay : replay 8 params Weight.E54.reg Weight.E54.source := by decide +kernel
#time theorem arcReplay5 : replay 8 params Weight.E54.A5.reg Weight.E54.A5.source := by decide +kernel
#time theorem arcReplay7 : replay 8 params Weight.E54.A7.reg Weight.E54.A7.source := by decide +kernel
#time theorem arcReplay13 : replay 8 params Weight.E54.A13.reg Weight.E54.A13.source := by decide +kernel
#time theorem arcReplay15 : replay 8 params Weight.E54.A15.reg Weight.E54.A15.source := by decide +kernel
#time theorem arcReplay23 : replay 8 params Weight.E54.A23.reg Weight.E54.A23.source := by decide +kernel
#time theorem arcReplay29 : replay 8 params Weight.E54.A29.reg Weight.E54.A29.source := by decide +kernel
#time theorem arcReplay39 : replay 8 params Weight.E54.A39.reg Weight.E54.A39.source := by decide +kernel
#time theorem arcReplay45 : replay 8 params Weight.E54.A45.reg Weight.E54.A45.source := by decide +kernel
#time theorem arcReplay61 : replay 8 params Weight.E54.A61.reg Weight.E54.A61.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.T54
