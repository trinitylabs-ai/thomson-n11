import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLR10
namespace Thomson.PackedShell.R10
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 10) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 23152559 false Broad10.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 23152559 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : replay 8 params R0.reg R0.source := by decide +kernel
#time theorem pos0 : Weight.positive R0.source = true := by decide +kernel
#time theorem lo0 : Weight.lo R0.reg Weight.Disk3.reg P R0.P = true := by decide +kernel
#time theorem hi0 : Weight.hi R0.reg Weight.Disk3.reg M R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : SideMask6.accepts R1.reg = true := by decide +kernel
#time theorem pair1 : SideMask6.paired R1.reg P M R1.P R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : replay 8 params R2.reg R2.source := by decide +kernel
#time theorem pos2 : Weight.positive R2.source = true := by decide +kernel
#time theorem lo2 : Weight.lo R2.reg Weight.Disk3.reg R1.P R2.P = true := by decide +kernel
#time theorem hi2 : Weight.hi R2.reg Weight.Disk3.reg R1.M R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : SideMask6.accepts R3.reg = true := by decide +kernel
#time theorem pair3 : SideMask6.paired R3.reg P M R3.P R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : replay 8 params R4.reg R4.source := by decide +kernel
#time theorem pos4 : Weight.positive R4.source = true := by decide +kernel
#time theorem lo4 : Weight.lo R4.reg Weight.Disk3.reg R3.P R4.P = true := by decide +kernel
#time theorem hi4 : Weight.hi R4.reg Weight.Disk3.reg R3.M R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : SideMask6.accepts R5.reg = true := by decide +kernel
#time theorem pair5 : SideMask6.paired R5.reg P M R5.P R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : SideMask6.accepts R6.reg = true := by decide +kernel
#time theorem pair6 : SideMask6.paired R6.reg R5.P R5.M R6.P R6.M = true := by decide +kernel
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
#time theorem rows27 : replay 8 params R27.reg R27.source := by decide +kernel
#time theorem pos27 : Weight.positive R27.source = true := by decide +kernel
#time theorem lo27 : Weight.lo R27.reg Weight.Disk3.reg R26.P R27.P = true := by decide +kernel
#time theorem hi27 : Weight.hi R27.reg Weight.Disk3.reg R26.M R27.M = true := by decide +kernel
#time theorem reg28 : valid R28.reg = true := by decide +kernel
#time theorem rows28 : SideMask6.accepts R28.reg = true := by decide +kernel
#time theorem pair28 : SideMask6.paired R28.reg P M R28.P R28.M = true := by decide +kernel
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
#time theorem lo31 : Weight.lo R31.reg Weight.Disk3.reg R30.P R31.P = true := by decide +kernel
#time theorem hi31 : Weight.hi R31.reg Weight.Disk3.reg R30.M R31.M = true := by decide +kernel
#time theorem reg32 : valid R32.reg = true := by decide +kernel
#time theorem rows32 : SideMask6.accepts R32.reg = true := by decide +kernel
#time theorem pair32 : SideMask6.paired R32.reg P M R32.P R32.M = true := by decide +kernel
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
#time theorem rows48 : SideMask6.accepts R48.reg = true := by decide +kernel
#time theorem pair48 : SideMask6.paired R48.reg R47.P R47.M R48.P R48.M = true := by decide +kernel
#time theorem reg49 : valid R49.reg = true := by decide +kernel
#time theorem rows49 : replay 8 params R49.reg R49.source := by decide +kernel
#time theorem pos49 : Weight.positive R49.source = true := by decide +kernel
#time theorem lo49 : Weight.lo R49.reg Weight.Disk3.reg R48.P R49.P = true := by decide +kernel
#time theorem hi49 : Weight.hi R49.reg Weight.Disk3.reg R48.M R49.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.R10
