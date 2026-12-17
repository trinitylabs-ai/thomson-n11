import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLS07
namespace Thomson.PackedShell.S07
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 7) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 24830280 false Broad07.source) := by decide +kernel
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
#time theorem rows3 : replay 8 params R3.reg R3.source := by decide +kernel
#time theorem pos3 : Weight.positive R3.source = true := by decide +kernel
#time theorem lo3 : Weight.lo R3.reg Weight.Disk3.reg R2.P R3.P = true := by decide +kernel
#time theorem hi3 : Weight.hi R3.reg Weight.Disk3.reg R2.M R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : SideMask6.accepts R4.reg = true := by decide +kernel
#time theorem pair4 : SideMask6.paired R4.reg P M R4.P R4.M = true := by decide +kernel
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
#time theorem rows12 : replay 8 params R12.reg R12.source := by decide +kernel
#time theorem pos12 : Weight.positive R12.source = true := by decide +kernel
#time theorem lo12 : Weight.lo R12.reg Weight.Disk3.reg R11.P R12.P = true := by decide +kernel
#time theorem hi12 : Weight.hi R12.reg Weight.Disk3.reg R11.M R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : SideMask6.accepts R13.reg = true := by decide +kernel
#time theorem pair13 : SideMask6.paired R13.reg P M R13.P R13.M = true := by decide +kernel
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
#time theorem rows17 : replay 8 params R17.reg R17.source := by decide +kernel
#time theorem pos17 : Weight.positive R17.source = true := by decide +kernel
#time theorem lo17 : Weight.lo R17.reg Weight.Disk3.reg R16.P R17.P = true := by decide +kernel
#time theorem hi17 : Weight.hi R17.reg Weight.Disk3.reg R16.M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem pair18 : SideMask6.paired R18.reg P M R18.P R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 8 params R19.reg R19.source := by decide +kernel
#time theorem pos19 : Weight.positive R19.source = true := by decide +kernel
#time theorem lo19 : Weight.lo R19.reg Weight.Disk3.reg R18.P R19.P = true := by decide +kernel
#time theorem hi19 : Weight.hi R19.reg Weight.Disk3.reg R18.M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : SideMask6.accepts R20.reg = true := by decide +kernel
#time theorem pair20 : SideMask6.paired R20.reg P M R20.P R20.M = true := by decide +kernel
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
#time theorem rows36 : replay 8 params R36.reg R36.source := by decide +kernel
#time theorem pos36 : Weight.positive R36.source = true := by decide +kernel
#time theorem lo36 : Weight.lo R36.reg Weight.Disk3.reg R35.P R36.P = true := by decide +kernel
#time theorem hi36 : Weight.hi R36.reg Weight.Disk3.reg R35.M R36.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.S07
