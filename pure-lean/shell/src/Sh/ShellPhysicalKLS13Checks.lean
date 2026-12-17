import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLS13
namespace Thomson.PackedShell.S13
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 13) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad13.source) := by decide +kernel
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
#time theorem pair9 : SideMask6.paired R9.reg R8.P R8.M R9.P R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : SideMask6.accepts R10.reg = true := by decide +kernel
#time theorem pair10 : SideMask6.paired R10.reg R9.P R9.M R10.P R10.M = true := by decide +kernel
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
#time theorem rows22 : replay 8 params R22.reg R22.source := by decide +kernel
#time theorem pos22 : Weight.positive R22.source = true := by decide +kernel
#time theorem lo22 : Weight.lo R22.reg Weight.Disk3.reg R21.P R22.P = true := by decide +kernel
#time theorem hi22 : Weight.hi R22.reg Weight.Disk3.reg R21.M R22.M = true := by decide +kernel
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
#time theorem rows30 : SideMask6.accepts R30.reg = true := by decide +kernel
#time theorem pair30 : SideMask6.paired R30.reg R29.P R29.M R30.P R30.M = true := by decide +kernel
#time theorem reg31 : valid R31.reg = true := by decide +kernel
#time theorem rows31 : SideMask6.accepts R31.reg = true := by decide +kernel
#time theorem pair31 : SideMask6.paired R31.reg R30.P R30.M R31.P R31.M = true := by decide +kernel
#time theorem reg32 : valid R32.reg = true := by decide +kernel
#time theorem rows32 : SideMask6.accepts R32.reg = true := by decide +kernel
#time theorem pair32 : SideMask6.paired R32.reg R31.P R31.M R32.P R32.M = true := by decide +kernel
#time theorem reg33 : valid R33.reg = true := by decide +kernel
#time theorem rows33 : replay 8 params R33.reg R33.source := by decide +kernel
#time theorem pos33 : Weight.positive R33.source = true := by decide +kernel
#time theorem lo33 : Weight.lo R33.reg Weight.Disk3.reg R32.P R33.P = true := by decide +kernel
#time theorem hi33 : Weight.hi R33.reg Weight.Disk3.reg R32.M R33.M = true := by decide +kernel
#time theorem reg34 : valid R34.reg = true := by decide +kernel
#time theorem rows34 : SideMask6.accepts R34.reg = true := by decide +kernel
#time theorem pair34 : SideMask6.paired R34.reg P M R34.P R34.M = true := by decide +kernel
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
#time theorem rows51 : SideMask6.accepts R51.reg = true := by decide +kernel
#time theorem pair51 : SideMask6.paired R51.reg R50.P R50.M R51.P R51.M = true := by decide +kernel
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
#time theorem rows55 : replay 8 params R55.reg R55.source := by decide +kernel
#time theorem pos55 : Weight.positive R55.source = true := by decide +kernel
#time theorem lo55 : Weight.lo R55.reg Weight.Disk3.reg R54.P R55.P = true := by decide +kernel
#time theorem hi55 : Weight.hi R55.reg Weight.Disk3.reg R54.M R55.M = true := by decide +kernel
#time theorem reg56 : valid R56.reg = true := by decide +kernel
#time theorem rows56 : SideMask6.accepts R56.reg = true := by decide +kernel
#time theorem pair56 : SideMask6.paired R56.reg P M R56.P R56.M = true := by decide +kernel
#time theorem reg57 : valid R57.reg = true := by decide +kernel
#time theorem rows57 : SideMask6.accepts R57.reg = true := by decide +kernel
#time theorem pair57 : SideMask6.paired R57.reg R56.P R56.M R57.P R57.M = true := by decide +kernel
#time theorem reg58 : valid R58.reg = true := by decide +kernel
#time theorem rows58 : SideMask6.accepts R58.reg = true := by decide +kernel
#time theorem pair58 : SideMask6.paired R58.reg R57.P R57.M R58.P R58.M = true := by decide +kernel
#time theorem reg59 : valid R59.reg = true := by decide +kernel
#time theorem rows59 : SideMask6.accepts R59.reg = true := by decide +kernel
#time theorem pair59 : SideMask6.paired R59.reg R58.P R58.M R59.P R59.M = true := by decide +kernel
#time theorem reg60 : valid R60.reg = true := by decide +kernel
#time theorem rows60 : SideMask6.accepts R60.reg = true := by decide +kernel
#time theorem pair60 : SideMask6.paired R60.reg R59.P R59.M R60.P R60.M = true := by decide +kernel
#time theorem reg61 : valid R61.reg = true := by decide +kernel
#time theorem rows61 : replay 8 params R61.reg R61.source := by decide +kernel
#time theorem pos61 : Weight.positive R61.source = true := by decide +kernel
#time theorem lo61 : Weight.lo R61.reg Weight.Disk3.reg R60.P R61.P = true := by decide +kernel
#time theorem hi61 : Weight.hi R61.reg Weight.Disk3.reg R60.M R61.M = true := by decide +kernel
#time theorem reg62 : valid R62.reg = true := by decide +kernel
#time theorem rows62 : SideMask6.accepts R62.reg = true := by decide +kernel
#time theorem pair62 : SideMask6.paired R62.reg P M R62.P R62.M = true := by decide +kernel
#time theorem reg63 : valid R63.reg = true := by decide +kernel
#time theorem rows63 : SideMask6.accepts R63.reg = true := by decide +kernel
#time theorem pair63 : SideMask6.paired R63.reg R62.P R62.M R63.P R63.M = true := by decide +kernel
#time theorem reg64 : valid R64.reg = true := by decide +kernel
#time theorem rows64 : SideMask6.accepts R64.reg = true := by decide +kernel
#time theorem pair64 : SideMask6.paired R64.reg R63.P R63.M R64.P R64.M = true := by decide +kernel
#time theorem reg65 : valid R65.reg = true := by decide +kernel
#time theorem rows65 : SideMask6.accepts R65.reg = true := by decide +kernel
#time theorem pair65 : SideMask6.paired R65.reg R64.P R64.M R65.P R65.M = true := by decide +kernel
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
#time theorem rows71 : replay 8 params R71.reg R71.source := by decide +kernel
#time theorem pos71 : Weight.positive R71.source = true := by decide +kernel
#time theorem lo71 : Weight.lo R71.reg Weight.Disk3.reg R70.P R71.P = true := by decide +kernel
#time theorem hi71 : Weight.hi R71.reg Weight.Disk3.reg R70.M R71.M = true := by decide +kernel
#time theorem reg72 : valid R72.reg = true := by decide +kernel
#time theorem rows72 : SideMask6.accepts R72.reg = true := by decide +kernel
#time theorem pair72 : SideMask6.paired R72.reg P M R72.P R72.M = true := by decide +kernel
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
#time theorem rows77 : replay 8 params R77.reg R77.source := by decide +kernel
#time theorem pos77 : Weight.positive R77.source = true := by decide +kernel
#time theorem lo77 : Weight.lo R77.reg Weight.Disk3.reg R76.P R77.P = true := by decide +kernel
#time theorem hi77 : Weight.hi R77.reg Weight.Disk3.reg R76.M R77.M = true := by decide +kernel
#time theorem reg78 : valid R78.reg = true := by decide +kernel
#time theorem rows78 : SideMask6.accepts R78.reg = true := by decide +kernel
#time theorem pair78 : SideMask6.paired R78.reg P M R78.P R78.M = true := by decide +kernel
#time theorem reg79 : valid R79.reg = true := by decide +kernel
#time theorem rows79 : SideMask6.accepts R79.reg = true := by decide +kernel
#time theorem pair79 : SideMask6.paired R79.reg R78.P R78.M R79.P R79.M = true := by decide +kernel
#time theorem reg80 : valid R80.reg = true := by decide +kernel
#time theorem rows80 : SideMask6.accepts R80.reg = true := by decide +kernel
#time theorem pair80 : SideMask6.paired R80.reg R79.P R79.M R80.P R80.M = true := by decide +kernel
#time theorem reg81 : valid R81.reg = true := by decide +kernel
#time theorem rows81 : SideMask6.accepts R81.reg = true := by decide +kernel
#time theorem pair81 : SideMask6.paired R81.reg R80.P R80.M R81.P R81.M = true := by decide +kernel
#time theorem reg82 : valid R82.reg = true := by decide +kernel
#time theorem rows82 : replay 8 params R82.reg R82.source := by decide +kernel
#time theorem pos82 : Weight.positive R82.source = true := by decide +kernel
#time theorem lo82 : Weight.lo R82.reg Weight.Disk3.reg R81.P R82.P = true := by decide +kernel
#time theorem hi82 : Weight.hi R82.reg Weight.Disk3.reg R81.M R82.M = true := by decide +kernel
#time theorem reg83 : valid R83.reg = true := by decide +kernel
#time theorem rows83 : SideMask6.accepts R83.reg = true := by decide +kernel
#time theorem pair83 : SideMask6.paired R83.reg P M R83.P R83.M = true := by decide +kernel
#time theorem reg84 : valid R84.reg = true := by decide +kernel
#time theorem rows84 : SideMask6.accepts R84.reg = true := by decide +kernel
#time theorem pair84 : SideMask6.paired R84.reg R83.P R83.M R84.P R84.M = true := by decide +kernel
#time theorem reg85 : valid R85.reg = true := by decide +kernel
#time theorem rows85 : SideMask6.accepts R85.reg = true := by decide +kernel
#time theorem pair85 : SideMask6.paired R85.reg R84.P R84.M R85.P R85.M = true := by decide +kernel
#time theorem reg86 : valid R86.reg = true := by decide +kernel
#time theorem rows86 : SideMask6.accepts R86.reg = true := by decide +kernel
#time theorem pair86 : SideMask6.paired R86.reg R85.P R85.M R86.P R86.M = true := by decide +kernel
#time theorem reg87 : valid R87.reg = true := by decide +kernel
#time theorem rows87 : SideMask6.accepts R87.reg = true := by decide +kernel
#time theorem pair87 : SideMask6.paired R87.reg R86.P R86.M R87.P R87.M = true := by decide +kernel
#time theorem reg88 : valid R88.reg = true := by decide +kernel
#time theorem rows88 : SideMask6.accepts R88.reg = true := by decide +kernel
#time theorem pair88 : SideMask6.paired R88.reg R87.P R87.M R88.P R88.M = true := by decide +kernel
#time theorem reg89 : valid R89.reg = true := by decide +kernel
#time theorem rows89 : SideMask6.accepts R89.reg = true := by decide +kernel
#time theorem pair89 : SideMask6.paired R89.reg R88.P R88.M R89.P R89.M = true := by decide +kernel
#time theorem reg90 : valid R90.reg = true := by decide +kernel
#time theorem rows90 : SideMask6.accepts R90.reg = true := by decide +kernel
#time theorem pair90 : SideMask6.paired R90.reg R89.P R89.M R90.P R90.M = true := by decide +kernel
#time theorem reg91 : valid R91.reg = true := by decide +kernel
#time theorem rows91 : SideMask6.accepts R91.reg = true := by decide +kernel
#time theorem pair91 : SideMask6.paired R91.reg R90.P R90.M R91.P R91.M = true := by decide +kernel
#time theorem reg92 : valid R92.reg = true := by decide +kernel
#time theorem rows92 : replay 8 params R92.reg R92.source := by decide +kernel
#time theorem pos92 : Weight.positive R92.source = true := by decide +kernel
#time theorem lo92 : Weight.lo R92.reg Weight.Disk3.reg R91.P R92.P = true := by decide +kernel
#time theorem hi92 : Weight.hi R92.reg Weight.Disk3.reg R91.M R92.M = true := by decide +kernel
#time theorem reg93 : valid R93.reg = true := by decide +kernel
#time theorem rows93 : SideMask6.accepts R93.reg = true := by decide +kernel
#time theorem pair93 : SideMask6.paired R93.reg P M R93.P R93.M = true := by decide +kernel
#time theorem reg94 : valid R94.reg = true := by decide +kernel
#time theorem rows94 : SideMask6.accepts R94.reg = true := by decide +kernel
#time theorem pair94 : SideMask6.paired R94.reg R93.P R93.M R94.P R94.M = true := by decide +kernel
#time theorem reg95 : valid R95.reg = true := by decide +kernel
#time theorem rows95 : replay 8 params R95.reg R95.source := by decide +kernel
#time theorem pos95 : Weight.positive R95.source = true := by decide +kernel
#time theorem lo95 : Weight.lo R95.reg Weight.Disk3.reg R94.P R95.P = true := by decide +kernel
#time theorem hi95 : Weight.hi R95.reg Weight.Disk3.reg R94.M R95.M = true := by decide +kernel
#time theorem reg96 : valid R96.reg = true := by decide +kernel
#time theorem rows96 : SideMask6.accepts R96.reg = true := by decide +kernel
#time theorem pair96 : SideMask6.paired R96.reg P M R96.P R96.M = true := by decide +kernel
#time theorem reg97 : valid R97.reg = true := by decide +kernel
#time theorem rows97 : SideMask6.accepts R97.reg = true := by decide +kernel
#time theorem pair97 : SideMask6.paired R97.reg R96.P R96.M R97.P R97.M = true := by decide +kernel
#time theorem reg98 : valid R98.reg = true := by decide +kernel
#time theorem rows98 : SideMask6.accepts R98.reg = true := by decide +kernel
#time theorem pair98 : SideMask6.paired R98.reg R97.P R97.M R98.P R98.M = true := by decide +kernel
#time theorem reg99 : valid R99.reg = true := by decide +kernel
#time theorem rows99 : SideMask6.accepts R99.reg = true := by decide +kernel
#time theorem pair99 : SideMask6.paired R99.reg R98.P R98.M R99.P R99.M = true := by decide +kernel
#time theorem reg100 : valid R100.reg = true := by decide +kernel
#time theorem rows100 : replay 8 params R100.reg R100.source := by decide +kernel
#time theorem pos100 : Weight.positive R100.source = true := by decide +kernel
#time theorem lo100 : Weight.lo R100.reg Weight.Disk3.reg R99.P R100.P = true := by decide +kernel
#time theorem hi100 : Weight.hi R100.reg Weight.Disk3.reg R99.M R100.M = true := by decide +kernel
#time theorem reg101 : valid R101.reg = true := by decide +kernel
#time theorem rows101 : SideMask6.accepts R101.reg = true := by decide +kernel
#time theorem pair101 : SideMask6.paired R101.reg P M R101.P R101.M = true := by decide +kernel
#time theorem reg102 : valid R102.reg = true := by decide +kernel
#time theorem rows102 : SideMask6.accepts R102.reg = true := by decide +kernel
#time theorem pair102 : SideMask6.paired R102.reg R101.P R101.M R102.P R102.M = true := by decide +kernel
#time theorem reg103 : valid R103.reg = true := by decide +kernel
#time theorem rows103 : SideMask6.accepts R103.reg = true := by decide +kernel
#time theorem pair103 : SideMask6.paired R103.reg R102.P R102.M R103.P R103.M = true := by decide +kernel
#time theorem reg104 : valid R104.reg = true := by decide +kernel
#time theorem rows104 : SideMask6.accepts R104.reg = true := by decide +kernel
#time theorem pair104 : SideMask6.paired R104.reg R103.P R103.M R104.P R104.M = true := by decide +kernel
#time theorem reg105 : valid R105.reg = true := by decide +kernel
#time theorem rows105 : SideMask6.accepts R105.reg = true := by decide +kernel
#time theorem pair105 : SideMask6.paired R105.reg R104.P R104.M R105.P R105.M = true := by decide +kernel
#time theorem reg106 : valid R106.reg = true := by decide +kernel
#time theorem rows106 : SideMask6.accepts R106.reg = true := by decide +kernel
#time theorem pair106 : SideMask6.paired R106.reg R105.P R105.M R106.P R106.M = true := by decide +kernel
#time theorem reg107 : valid R107.reg = true := by decide +kernel
#time theorem rows107 : SideMask6.accepts R107.reg = true := by decide +kernel
#time theorem pair107 : SideMask6.paired R107.reg R106.P R106.M R107.P R107.M = true := by decide +kernel
#time theorem reg108 : valid R108.reg = true := by decide +kernel
#time theorem rows108 : SideMask6.accepts R108.reg = true := by decide +kernel
#time theorem pair108 : SideMask6.paired R108.reg R107.P R107.M R108.P R108.M = true := by decide +kernel
#time theorem reg109 : valid R109.reg = true := by decide +kernel
#time theorem rows109 : replay 8 params R109.reg R109.source := by decide +kernel
#time theorem pos109 : Weight.positive R109.source = true := by decide +kernel
#time theorem lo109 : Weight.lo R109.reg Weight.Disk3.reg R108.P R109.P = true := by decide +kernel
#time theorem hi109 : Weight.hi R109.reg Weight.Disk3.reg R108.M R109.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.S13
