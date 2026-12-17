import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLO37
namespace Thomson.PackedShell.O37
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 37) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 21474837 false Broad37.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 21474837 true jet) := by decide +kernel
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
#time theorem rows6 : SideMask6.accepts R6.reg = true := by decide +kernel
#time theorem pair6 : SideMask6.paired R6.reg R5.P R5.M R6.P R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : SideMask6.accepts R7.reg = true := by decide +kernel
#time theorem pair7 : SideMask6.paired R7.reg R6.P R6.M R7.P R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : replay 8 params R8.reg R8.source := by decide +kernel
#time theorem pos8 : Weight.positive R8.source = true := by decide +kernel
#time theorem lo8 : Weight.lo R8.reg Weight.Disk3.reg R7.P R8.P = true := by decide +kernel
#time theorem hi8 : Weight.hi R8.reg Weight.Disk3.reg R7.M R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : SideMask6.accepts R9.reg = true := by decide +kernel
#time theorem pair9 : SideMask6.paired R9.reg P M R9.P R9.M = true := by decide +kernel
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
#time theorem rows13 : replay 8 params R13.reg R13.source := by decide +kernel
#time theorem pos13 : Weight.positive R13.source = true := by decide +kernel
#time theorem lo13 : Weight.lo R13.reg Weight.Disk3.reg R12.P R13.P = true := by decide +kernel
#time theorem hi13 : Weight.hi R13.reg Weight.Disk3.reg R12.M R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : SideMask6.accepts R14.reg = true := by decide +kernel
#time theorem pair14 : SideMask6.paired R14.reg P M R14.P R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : SideMask6.accepts R15.reg = true := by decide +kernel
#time theorem pair15 : SideMask6.paired R15.reg R14.P R14.M R15.P R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem pair16 : SideMask6.paired R16.reg R15.P R15.M R16.P R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : SideMask6.accepts R17.reg = true := by decide +kernel
#time theorem pair17 : SideMask6.paired R17.reg R16.P R16.M R17.P R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem pair18 : SideMask6.paired R18.reg R17.P R17.M R18.P R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 8 params R19.reg R19.source := by decide +kernel
#time theorem pos19 : Weight.positive R19.source = true := by decide +kernel
#time theorem lo19 : Weight.lo R19.reg Weight.Disk3.reg R18.P R19.P = true := by decide +kernel
#time theorem hi19 : Weight.hi R19.reg Weight.Disk3.reg R18.M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : SideMask6.accepts R20.reg = true := by decide +kernel
#time theorem pair20 : SideMask6.paired R20.reg P M R20.P R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : SideMask6.accepts R21.reg = true := by decide +kernel
#time theorem pair21 : SideMask6.paired R21.reg R20.P R20.M R21.P R21.M = true := by decide +kernel
#time theorem reg22 : valid R22.reg = true := by decide +kernel
#time theorem rows22 : SideMask6.accepts R22.reg = true := by decide +kernel
#time theorem pair22 : SideMask6.paired R22.reg R21.P R21.M R22.P R22.M = true := by decide +kernel
#time theorem reg23 : valid R23.reg = true := by decide +kernel
#time theorem rows23 : replay 8 params R23.reg R23.source := by decide +kernel
#time theorem pos23 : Weight.positive R23.source = true := by decide +kernel
#time theorem lo23 : Weight.lo R23.reg Weight.Disk3.reg R22.P R23.P = true := by decide +kernel
#time theorem hi23 : Weight.hi R23.reg Weight.Disk3.reg R22.M R23.M = true := by decide +kernel
#time theorem reg24 : valid R24.reg = true := by decide +kernel
#time theorem rows24 : SideMask6.accepts R24.reg = true := by decide +kernel
#time theorem pair24 : SideMask6.paired R24.reg P M R24.P R24.M = true := by decide +kernel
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
#time theorem rows31 : replay 8 params R31.reg R31.source := by decide +kernel
#time theorem pos31 : Weight.positive R31.source = true := by decide +kernel
#time theorem lo31 : Weight.lo R31.reg Weight.Disk3.reg R30.P R31.P = true := by decide +kernel
#time theorem hi31 : Weight.hi R31.reg Weight.Disk3.reg R30.M R31.M = true := by decide +kernel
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
#time theorem rows46 : replay 8 params R46.reg R46.source := by decide +kernel
#time theorem pos46 : Weight.positive R46.source = true := by decide +kernel
#time theorem lo46 : Weight.lo R46.reg Weight.Disk3.reg R45.P R46.P = true := by decide +kernel
#time theorem hi46 : Weight.hi R46.reg Weight.Disk3.reg R45.M R46.M = true := by decide +kernel
#time theorem reg47 : valid R47.reg = true := by decide +kernel
#time theorem rows47 : SideMask6.accepts R47.reg = true := by decide +kernel
#time theorem pair47 : SideMask6.paired R47.reg P M R47.P R47.M = true := by decide +kernel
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
#time theorem rows52 : replay 8 params R52.reg R52.source := by decide +kernel
#time theorem pos52 : Weight.positive R52.source = true := by decide +kernel
#time theorem lo52 : Weight.lo R52.reg Weight.Disk3.reg R51.P R52.P = true := by decide +kernel
#time theorem hi52 : Weight.hi R52.reg Weight.Disk3.reg R51.M R52.M = true := by decide +kernel
#time theorem reg53 : valid R53.reg = true := by decide +kernel
#time theorem rows53 : SideMask6.accepts R53.reg = true := by decide +kernel
#time theorem pair53 : SideMask6.paired R53.reg P M R53.P R53.M = true := by decide +kernel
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
#time theorem rows63 : SideMask6.accepts R63.reg = true := by decide +kernel
#time theorem pair63 : SideMask6.paired R63.reg R62.P R62.M R63.P R63.M = true := by decide +kernel
#time theorem reg64 : valid R64.reg = true := by decide +kernel
#time theorem rows64 : SideMask6.accepts R64.reg = true := by decide +kernel
#time theorem pair64 : SideMask6.paired R64.reg R63.P R63.M R64.P R64.M = true := by decide +kernel
#time theorem reg65 : valid R65.reg = true := by decide +kernel
#time theorem rows65 : replay 8 params R65.reg R65.source := by decide +kernel
#time theorem pos65 : Weight.positive R65.source = true := by decide +kernel
#time theorem lo65 : Weight.lo R65.reg Weight.Disk3.reg R64.P R65.P = true := by decide +kernel
#time theorem hi65 : Weight.hi R65.reg Weight.Disk3.reg R64.M R65.M = true := by decide +kernel
#time theorem reg66 : valid R66.reg = true := by decide +kernel
#time theorem rows66 : SideMask6.accepts R66.reg = true := by decide +kernel
#time theorem pair66 : SideMask6.paired R66.reg P M R66.P R66.M = true := by decide +kernel
#time theorem reg67 : valid R67.reg = true := by decide +kernel
#time theorem rows67 : replay 8 params R67.reg R67.source := by decide +kernel
#time theorem pos67 : Weight.positive R67.source = true := by decide +kernel
#time theorem lo67 : Weight.lo R67.reg Weight.Disk3.reg R66.P R67.P = true := by decide +kernel
#time theorem hi67 : Weight.hi R67.reg Weight.Disk3.reg R66.M R67.M = true := by decide +kernel
#time theorem reg68 : valid R68.reg = true := by decide +kernel
#time theorem rows68 : SideMask6.accepts R68.reg = true := by decide +kernel
#time theorem pair68 : SideMask6.paired R68.reg P M R68.P R68.M = true := by decide +kernel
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
#time theorem rows72 : replay 8 params R72.reg R72.source := by decide +kernel
#time theorem pos72 : Weight.positive R72.source = true := by decide +kernel
#time theorem lo72 : Weight.lo R72.reg Weight.Disk3.reg R71.P R72.P = true := by decide +kernel
#time theorem hi72 : Weight.hi R72.reg Weight.Disk3.reg R71.M R72.M = true := by decide +kernel
#time theorem reg73 : valid R73.reg = true := by decide +kernel
#time theorem rows73 : SideMask6.accepts R73.reg = true := by decide +kernel
#time theorem pair73 : SideMask6.paired R73.reg P M R73.P R73.M = true := by decide +kernel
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
#time theorem rows80 : replay 8 params R80.reg R80.source := by decide +kernel
#time theorem pos80 : Weight.positive R80.source = true := by decide +kernel
#time theorem lo80 : Weight.lo R80.reg Weight.Disk3.reg R79.P R80.P = true := by decide +kernel
#time theorem hi80 : Weight.hi R80.reg Weight.Disk3.reg R79.M R80.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.O37
