import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLQ54
namespace Thomson.PackedShell.Q54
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
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 22481470 false Broad54.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 22481470 true jet) := by decide +kernel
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
#time theorem pair14 : SideMask6.paired R14.reg P M R14.P R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : SideMask6.accepts R15.reg = true := by decide +kernel
#time theorem pair15 : SideMask6.paired R15.reg R14.P R14.M R15.P R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem pair16 : SideMask6.paired R16.reg R15.P R15.M R16.P R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : replay 8 params R17.reg R17.source := by decide +kernel
#time theorem pos17 : Weight.positive R17.source = true := by decide +kernel
#time theorem lo17 : Weight.lo R17.reg Weight.Disk3.reg R16.P R17.P = true := by decide +kernel
#time theorem hi17 : Weight.hi R17.reg Weight.Disk3.reg R16.M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem pair18 : SideMask6.paired R18.reg P M R18.P R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : SideMask6.accepts R19.reg = true := by decide +kernel
#time theorem pair19 : SideMask6.paired R19.reg R18.P R18.M R19.P R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 8 params R20.reg R20.source := by decide +kernel
#time theorem pos20 : Weight.positive R20.source = true := by decide +kernel
#time theorem lo20 : Weight.lo R20.reg Weight.Disk3.reg R19.P R20.P = true := by decide +kernel
#time theorem hi20 : Weight.hi R20.reg Weight.Disk3.reg R19.M R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : SideMask6.accepts R21.reg = true := by decide +kernel
#time theorem pair21 : SideMask6.paired R21.reg P M R21.P R21.M = true := by decide +kernel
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
#time theorem rows28 : replay 8 params R28.reg R28.source := by decide +kernel
#time theorem pos28 : Weight.positive R28.source = true := by decide +kernel
#time theorem lo28 : Weight.lo R28.reg Weight.Disk3.reg R27.P R28.P = true := by decide +kernel
#time theorem hi28 : Weight.hi R28.reg Weight.Disk3.reg R27.M R28.M = true := by decide +kernel
#time theorem reg29 : valid R29.reg = true := by decide +kernel
#time theorem rows29 : SideMask6.accepts R29.reg = true := by decide +kernel
#time theorem pair29 : SideMask6.paired R29.reg P M R29.P R29.M = true := by decide +kernel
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
#time theorem rows39 : SideMask6.accepts R39.reg = true := by decide +kernel
#time theorem pair39 : SideMask6.paired R39.reg P M R39.P R39.M = true := by decide +kernel
#time theorem reg40 : valid R40.reg = true := by decide +kernel
#time theorem rows40 : SideMask6.accepts R40.reg = true := by decide +kernel
#time theorem pair40 : SideMask6.paired R40.reg R39.P R39.M R40.P R40.M = true := by decide +kernel
#time theorem reg41 : valid R41.reg = true := by decide +kernel
#time theorem rows41 : replay 8 params R41.reg R41.source := by decide +kernel
#time theorem pos41 : Weight.positive R41.source = true := by decide +kernel
#time theorem lo41 : Weight.lo R41.reg Weight.Disk3.reg R40.P R41.P = true := by decide +kernel
#time theorem hi41 : Weight.hi R41.reg Weight.Disk3.reg R40.M R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : SideMask6.accepts R42.reg = true := by decide +kernel
#time theorem pair42 : SideMask6.paired R42.reg P M R42.P R42.M = true := by decide +kernel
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
#time theorem pair46 : SideMask6.paired R46.reg P M R46.P R46.M = true := by decide +kernel
#time theorem reg47 : valid R47.reg = true := by decide +kernel
#time theorem rows47 : SideMask6.accepts R47.reg = true := by decide +kernel
#time theorem pair47 : SideMask6.paired R47.reg R46.P R46.M R47.P R47.M = true := by decide +kernel
#time theorem reg48 : valid R48.reg = true := by decide +kernel
#time theorem rows48 : replay 8 params R48.reg R48.source := by decide +kernel
#time theorem pos48 : Weight.positive R48.source = true := by decide +kernel
#time theorem lo48 : Weight.lo R48.reg Weight.Disk3.reg R47.P R48.P = true := by decide +kernel
#time theorem hi48 : Weight.hi R48.reg Weight.Disk3.reg R47.M R48.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.Q54
