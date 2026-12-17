import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLM08
namespace Thomson.PackedShell.M08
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 8) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 16106128 false Broad08.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 16106128 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : SideMask6.accepts R0.reg = true := by decide +kernel
#time theorem pair0 : SideMask6.paired R0.reg P M R0.P R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : SideMask6.accepts R1.reg = true := by decide +kernel
#time theorem pair1 : SideMask6.paired R1.reg R0.P R0.M R1.P R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : replay 8 params R2.reg R2.source := by decide +kernel
#time theorem pos2 : Weight.positive R2.source = true := by decide +kernel
#time theorem lo2 : Weight.lo R2.reg Weight.Disk3.reg R1.P R2.P = true := by decide +kernel
#time theorem hi2 : Weight.hi R2.reg Weight.Disk3.reg R1.M R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : replay 8 params R3.reg R3.source := by decide +kernel
#time theorem pos3 : Weight.positive R3.source = true := by decide +kernel
#time theorem lo3 : Weight.lo R3.reg Weight.Disk3.reg P R3.P = true := by decide +kernel
#time theorem hi3 : Weight.hi R3.reg Weight.Disk3.reg M R3.M = true := by decide +kernel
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
#time theorem rows9 : replay 8 params R9.reg R9.source := by decide +kernel
#time theorem pos9 : Weight.positive R9.source = true := by decide +kernel
#time theorem lo9 : Weight.lo R9.reg Weight.Disk3.reg R8.P R9.P = true := by decide +kernel
#time theorem hi9 : Weight.hi R9.reg Weight.Disk3.reg R8.M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : SideMask6.accepts R10.reg = true := by decide +kernel
#time theorem pair10 : SideMask6.paired R10.reg P M R10.P R10.M = true := by decide +kernel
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
#time theorem rows18 : replay 8 params R18.reg R18.source := by decide +kernel
#time theorem pos18 : Weight.positive R18.source = true := by decide +kernel
#time theorem lo18 : Weight.lo R18.reg Weight.Disk3.reg R17.P R18.P = true := by decide +kernel
#time theorem hi18 : Weight.hi R18.reg Weight.Disk3.reg R17.M R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : SideMask6.accepts R19.reg = true := by decide +kernel
#time theorem pair19 : SideMask6.paired R19.reg P M R19.P R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 8 params R20.reg R20.source := by decide +kernel
#time theorem pos20 : Weight.positive R20.source = true := by decide +kernel
#time theorem lo20 : Weight.lo R20.reg Weight.Disk3.reg R19.P R20.P = true := by decide +kernel
#time theorem hi20 : Weight.hi R20.reg Weight.Disk3.reg R19.M R20.M = true := by decide +kernel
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
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.M08
