import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLS30
namespace Thomson.PackedShell.S30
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 30) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad30.source) := by decide +kernel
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
#time theorem rows14 : replay 8 params R14.reg R14.source := by decide +kernel
#time theorem pos14 : Weight.positive R14.source = true := by decide +kernel
#time theorem lo14 : Weight.lo R14.reg Weight.Disk3.reg R13.P R14.P = true := by decide +kernel
#time theorem hi14 : Weight.hi R14.reg Weight.Disk3.reg R13.M R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : SideMask6.accepts R15.reg = true := by decide +kernel
#time theorem pair15 : SideMask6.paired R15.reg P M R15.P R15.M = true := by decide +kernel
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
#time theorem rows25 : replay 8 params R25.reg R25.source := by decide +kernel
#time theorem pos25 : Weight.positive R25.source = true := by decide +kernel
#time theorem lo25 : Weight.lo R25.reg Weight.Disk3.reg R24.P R25.P = true := by decide +kernel
#time theorem hi25 : Weight.hi R25.reg Weight.Disk3.reg R24.M R25.M = true := by decide +kernel
#time theorem reg26 : valid R26.reg = true := by decide +kernel
#time theorem rows26 : SideMask6.accepts R26.reg = true := by decide +kernel
#time theorem pair26 : SideMask6.paired R26.reg P M R26.P R26.M = true := by decide +kernel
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
#time theorem rows35 : replay 8 params R35.reg R35.source := by decide +kernel
#time theorem pos35 : Weight.positive R35.source = true := by decide +kernel
#time theorem lo35 : Weight.lo R35.reg Weight.Disk3.reg R34.P R35.P = true := by decide +kernel
#time theorem hi35 : Weight.hi R35.reg Weight.Disk3.reg R34.M R35.M = true := by decide +kernel
#time theorem reg36 : valid R36.reg = true := by decide +kernel
#time theorem rows36 : SideMask6.accepts R36.reg = true := by decide +kernel
#time theorem pair36 : SideMask6.paired R36.reg P M R36.P R36.M = true := by decide +kernel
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
#time theorem lo48 : Weight.lo R48.reg Weight.E30.reg R47.P R48.P = true := by decide +kernel
#time theorem hi48 : Weight.hi R48.reg Weight.E30.reg R47.M R48.M = true := by decide +kernel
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
#time theorem rows61 : SideMask6.accepts R61.reg = true := by decide +kernel
#time theorem pair61 : SideMask6.paired R61.reg R60.P R60.M R61.P R61.M = true := by decide +kernel
#time theorem reg62 : valid R62.reg = true := by decide +kernel
#time theorem rows62 : replay 8 params R62.reg R62.source := by decide +kernel
#time theorem pos62 : Weight.positive R62.source = true := by decide +kernel
#time theorem lo62 : Weight.lo R62.reg Weight.Disk3.reg R61.P R62.P = true := by decide +kernel
#time theorem hi62 : Weight.hi R62.reg Weight.Disk3.reg R61.M R62.M = true := by decide +kernel
#time theorem reg63 : valid R63.reg = true := by decide +kernel
#time theorem rows63 : SideMask6.accepts R63.reg = true := by decide +kernel
#time theorem pair63 : SideMask6.paired R63.reg P M R63.P R63.M = true := by decide +kernel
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
#time theorem rows69 : replay 8 params R69.reg R69.source := by decide +kernel
#time theorem pos69 : Weight.positive R69.source = true := by decide +kernel
#time theorem lo69 : Weight.lo R69.reg Weight.Disk3.reg R68.P R69.P = true := by decide +kernel
#time theorem hi69 : Weight.hi R69.reg Weight.Disk3.reg R68.M R69.M = true := by decide +kernel
#time theorem reg70 : valid R70.reg = true := by decide +kernel
#time theorem rows70 : SideMask6.accepts R70.reg = true := by decide +kernel
#time theorem pair70 : SideMask6.paired R70.reg P M R70.P R70.M = true := by decide +kernel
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
#time theorem rows78 : replay 8 params R78.reg R78.source := by decide +kernel
#time theorem pos78 : Weight.positive R78.source = true := by decide +kernel
#time theorem lo78 : Weight.lo R78.reg Weight.E30.reg R77.P R78.P = true := by decide +kernel
#time theorem hi78 : Weight.hi R78.reg Weight.E30.reg R77.M R78.M = true := by decide +kernel
#time theorem reg79 : valid R79.reg = true := by decide +kernel
#time theorem rows79 : SideMask6.accepts R79.reg = true := by decide +kernel
#time theorem pair79 : SideMask6.paired R79.reg P M R79.P R79.M = true := by decide +kernel
#time theorem reg80 : valid R80.reg = true := by decide +kernel
#time theorem rows80 : SideMask6.accepts R80.reg = true := by decide +kernel
#time theorem pair80 : SideMask6.paired R80.reg R79.P R79.M R80.P R80.M = true := by decide +kernel
#time theorem reg81 : valid R81.reg = true := by decide +kernel
#time theorem rows81 : SideMask6.accepts R81.reg = true := by decide +kernel
#time theorem pair81 : SideMask6.paired R81.reg R80.P R80.M R81.P R81.M = true := by decide +kernel
#time theorem reg82 : valid R82.reg = true := by decide +kernel
#time theorem rows82 : SideMask6.accepts R82.reg = true := by decide +kernel
#time theorem pair82 : SideMask6.paired R82.reg R81.P R81.M R82.P R82.M = true := by decide +kernel
#time theorem reg83 : valid R83.reg = true := by decide +kernel
#time theorem rows83 : replay 8 params R83.reg R83.source := by decide +kernel
#time theorem pos83 : Weight.positive R83.source = true := by decide +kernel
#time theorem lo83 : Weight.lo R83.reg Weight.Disk3.reg R82.P R83.P = true := by decide +kernel
#time theorem hi83 : Weight.hi R83.reg Weight.Disk3.reg R82.M R83.M = true := by decide +kernel
#time theorem reg84 : valid R84.reg = true := by decide +kernel
#time theorem rows84 : SideMask6.accepts R84.reg = true := by decide +kernel
#time theorem pair84 : SideMask6.paired R84.reg P M R84.P R84.M = true := by decide +kernel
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
#time theorem rows88 : replay 8 params R88.reg R88.source := by decide +kernel
#time theorem pos88 : Weight.positive R88.source = true := by decide +kernel
#time theorem lo88 : Weight.lo R88.reg Weight.Disk3.reg R87.P R88.P = true := by decide +kernel
#time theorem hi88 : Weight.hi R88.reg Weight.Disk3.reg R87.M R88.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#time theorem ellReplay : replay 8 params Weight.E30.reg Weight.E30.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.S30
