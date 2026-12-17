import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLS53
namespace Thomson.PackedShell.S53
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 53) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad53.source) := by decide +kernel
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
#time theorem rows4 : replay 8 params R4.reg R4.source := by decide +kernel
#time theorem pos4 : Weight.positive R4.source = true := by decide +kernel
#time theorem lo4 : Weight.lo R4.reg Weight.Disk3.reg R3.P R4.P = true := by decide +kernel
#time theorem hi4 : Weight.hi R4.reg Weight.Disk3.reg R3.M R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : SideMask6.accepts R5.reg = true := by decide +kernel
#time theorem pair5 : SideMask6.paired R5.reg P M R5.P R5.M = true := by decide +kernel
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
#time theorem rows9 : SideMask6.accepts R9.reg = true := by decide +kernel
#time theorem pair9 : SideMask6.paired R9.reg R8.P R8.M R9.P R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 8 params R10.reg R10.source := by decide +kernel
#time theorem pos10 : Weight.positive R10.source = true := by decide +kernel
#time theorem lo10 : Weight.lo R10.reg Weight.Disk3.reg R9.P R10.P = true := by decide +kernel
#time theorem hi10 : Weight.hi R10.reg Weight.Disk3.reg R9.M R10.M = true := by decide +kernel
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
#time theorem lo23 : Weight.lo R23.reg Weight.E53.reg R22.P R23.P = true := by decide +kernel
#time theorem hi23 : Weight.hi R23.reg Weight.E53.reg R22.M R23.M = true := by decide +kernel
#time theorem reg24 : valid R24.reg = true := by decide +kernel
#time theorem rows24 : replay 8 params R24.reg R24.source := by decide +kernel
#time theorem pos24 : Weight.positive R24.source = true := by decide +kernel
#time theorem lo24 : Weight.lo R24.reg Weight.E53.A5.reg R23.P R24.P = true := by decide +kernel
#time theorem hi24 : Weight.hi R24.reg Weight.E53.A5.reg R23.M R24.M = true := by decide +kernel
#time theorem reg25 : valid R25.reg = true := by decide +kernel
#time theorem rows25 : SideMask6.accepts R25.reg = true := by decide +kernel
#time theorem pair25 : SideMask6.paired R25.reg P M R25.P R25.M = true := by decide +kernel
#time theorem reg26 : valid R26.reg = true := by decide +kernel
#time theorem rows26 : replay 8 params R26.reg R26.source := by decide +kernel
#time theorem pos26 : Weight.positive R26.source = true := by decide +kernel
#time theorem lo26 : Weight.lo R26.reg Weight.Disk3.reg R25.P R26.P = true := by decide +kernel
#time theorem hi26 : Weight.hi R26.reg Weight.Disk3.reg R25.M R26.M = true := by decide +kernel
#time theorem reg27 : valid R27.reg = true := by decide +kernel
#time theorem rows27 : SideMask6.accepts R27.reg = true := by decide +kernel
#time theorem pair27 : SideMask6.paired R27.reg P M R27.P R27.M = true := by decide +kernel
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
#time theorem rows40 : SideMask6.accepts R40.reg = true := by decide +kernel
#time theorem pair40 : SideMask6.paired R40.reg R39.P R39.M R40.P R40.M = true := by decide +kernel
#time theorem reg41 : valid R41.reg = true := by decide +kernel
#time theorem rows41 : SideMask6.accepts R41.reg = true := by decide +kernel
#time theorem pair41 : SideMask6.paired R41.reg R40.P R40.M R41.P R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : replay 8 params R42.reg R42.source := by decide +kernel
#time theorem pos42 : Weight.positive R42.source = true := by decide +kernel
#time theorem lo42 : Weight.lo R42.reg Weight.E53.reg R41.P R42.P = true := by decide +kernel
#time theorem hi42 : Weight.hi R42.reg Weight.E53.reg R41.M R42.M = true := by decide +kernel
#time theorem reg43 : valid R43.reg = true := by decide +kernel
#time theorem rows43 : replay 8 params R43.reg R43.source := by decide +kernel
#time theorem pos43 : Weight.positive R43.source = true := by decide +kernel
#time theorem lo43 : Weight.lo R43.reg Weight.E53.A7.reg R42.P R43.P = true := by decide +kernel
#time theorem hi43 : Weight.hi R43.reg Weight.E53.A7.reg R42.M R43.M = true := by decide +kernel
#time theorem reg44 : valid R44.reg = true := by decide +kernel
#time theorem rows44 : replay 8 params R44.reg R44.source := by decide +kernel
#time theorem pos44 : Weight.positive R44.source = true := by decide +kernel
#time theorem lo44 : Weight.lo R44.reg Weight.E53.A7.reg R43.P R44.P = true := by decide +kernel
#time theorem hi44 : Weight.hi R44.reg Weight.E53.A7.reg R43.M R44.M = true := by decide +kernel
#time theorem reg45 : valid R45.reg = true := by decide +kernel
#time theorem rows45 : replay 8 params R45.reg R45.source := by decide +kernel
#time theorem pos45 : Weight.positive R45.source = true := by decide +kernel
#time theorem lo45 : Weight.lo R45.reg Weight.E53.A23.reg R44.P R45.P = true := by decide +kernel
#time theorem hi45 : Weight.hi R45.reg Weight.E53.A23.reg R44.M R45.M = true := by decide +kernel
#time theorem reg46 : valid R46.reg = true := by decide +kernel
#time theorem rows46 : replay 8 params R46.reg R46.source := by decide +kernel
#time theorem pos46 : Weight.positive R46.source = true := by decide +kernel
#time theorem lo46 : Weight.lo R46.reg Weight.E53.A23.reg R45.P R46.P = true := by decide +kernel
#time theorem hi46 : Weight.hi R46.reg Weight.E53.A23.reg R45.M R46.M = true := by decide +kernel
#time theorem reg47 : valid R47.reg = true := by decide +kernel
#time theorem rows47 : replay 8 params R47.reg R47.source := by decide +kernel
#time theorem pos47 : Weight.positive R47.source = true := by decide +kernel
#time theorem lo47 : Weight.lo R47.reg Weight.E53.A39.reg R46.P R47.P = true := by decide +kernel
#time theorem hi47 : Weight.hi R47.reg Weight.E53.A39.reg R46.M R47.M = true := by decide +kernel
#time theorem reg48 : valid R48.reg = true := by decide +kernel
#time theorem rows48 : replay 8 params R48.reg R48.source := by decide +kernel
#time theorem pos48 : Weight.positive R48.source = true := by decide +kernel
#time theorem lo48 : Weight.lo R48.reg Weight.E53.A39.reg R47.P R48.P = true := by decide +kernel
#time theorem hi48 : Weight.hi R48.reg Weight.E53.A39.reg R47.M R48.M = true := by decide +kernel
#time theorem reg49 : valid R49.reg = true := by decide +kernel
#time theorem rows49 : SideMask6.accepts R49.reg = true := by decide +kernel
#time theorem pair49 : SideMask6.paired R49.reg P M R49.P R49.M = true := by decide +kernel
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
#time theorem pair67 : SideMask6.paired R67.reg R66.P R66.M R67.P R67.M = true := by decide +kernel
#time theorem reg68 : valid R68.reg = true := by decide +kernel
#time theorem rows68 : SideMask6.accepts R68.reg = true := by decide +kernel
#time theorem pair68 : SideMask6.paired R68.reg R67.P R67.M R68.P R68.M = true := by decide +kernel
#time theorem reg69 : valid R69.reg = true := by decide +kernel
#time theorem rows69 : replay 8 params R69.reg R69.source := by decide +kernel
#time theorem pos69 : Weight.positive R69.source = true := by decide +kernel
#time theorem lo69 : Weight.lo R69.reg Weight.E53.reg R68.P R69.P = true := by decide +kernel
#time theorem hi69 : Weight.hi R69.reg Weight.E53.reg R68.M R69.M = true := by decide +kernel
#time theorem reg70 : valid R70.reg = true := by decide +kernel
#time theorem rows70 : replay 8 params R70.reg R70.source := by decide +kernel
#time theorem pos70 : Weight.positive R70.source = true := by decide +kernel
#time theorem lo70 : Weight.lo R70.reg Weight.E53.A13.reg R69.P R70.P = true := by decide +kernel
#time theorem hi70 : Weight.hi R70.reg Weight.E53.A13.reg R69.M R70.M = true := by decide +kernel
#time theorem reg71 : valid R71.reg = true := by decide +kernel
#time theorem rows71 : SideMask6.accepts R71.reg = true := by decide +kernel
#time theorem pair71 : SideMask6.paired R71.reg P M R71.P R71.M = true := by decide +kernel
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
#time theorem rows78 : replay 8 params R78.reg R78.source := by decide +kernel
#time theorem pos78 : Weight.positive R78.source = true := by decide +kernel
#time theorem lo78 : Weight.lo R78.reg Weight.E53.reg R77.P R78.P = true := by decide +kernel
#time theorem hi78 : Weight.hi R78.reg Weight.E53.reg R77.M R78.M = true := by decide +kernel
#time theorem reg79 : valid R79.reg = true := by decide +kernel
#time theorem rows79 : replay 8 params R79.reg R79.source := by decide +kernel
#time theorem pos79 : Weight.positive R79.source = true := by decide +kernel
#time theorem lo79 : Weight.lo R79.reg Weight.E53.A15.reg R78.P R79.P = true := by decide +kernel
#time theorem hi79 : Weight.hi R79.reg Weight.E53.A15.reg R78.M R79.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#time theorem ellReplay : replay 8 params Weight.E53.reg Weight.E53.source := by decide +kernel
#time theorem arcReplay5 : replay 8 params Weight.E53.A5.reg Weight.E53.A5.source := by decide +kernel
#time theorem arcReplay7 : replay 8 params Weight.E53.A7.reg Weight.E53.A7.source := by decide +kernel
#time theorem arcReplay13 : replay 8 params Weight.E53.A13.reg Weight.E53.A13.source := by decide +kernel
#time theorem arcReplay15 : replay 8 params Weight.E53.A15.reg Weight.E53.A15.source := by decide +kernel
#time theorem arcReplay23 : replay 8 params Weight.E53.A23.reg Weight.E53.A23.source := by decide +kernel
#time theorem arcReplay39 : replay 8 params Weight.E53.A39.reg Weight.E53.A39.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.S53
