import SideSupport6
import SideMaskDeltaInt
import ShellPhysicalKLM52
namespace Thomson.PackedShell.M52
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 52) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 16106128 false Broad52.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 16106128 true jet) := by decide +kernel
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
#time theorem rows6 : replay 8 params R6.reg R6.source := by decide +kernel
#time theorem pos6 : Weight.positive R6.source = true := by decide +kernel
#time theorem lo6 : Weight.lo R6.reg Weight.Disk3.reg R5.P R6.P = true := by decide +kernel
#time theorem hi6 : Weight.hi R6.reg Weight.Disk3.reg R5.M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : SideMask6.accepts R7.reg = true := by decide +kernel
#time theorem pair7 : SideMask6.paired R7.reg P M R7.P R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : replay 8 params R8.reg R8.source := by decide +kernel
#time theorem pos8 : Weight.positive R8.source = true := by decide +kernel
#time theorem lo8 : Weight.lo R8.reg Weight.Disk3.reg R7.P R8.P = true := by decide +kernel
#time theorem hi8 : Weight.hi R8.reg Weight.Disk3.reg R7.M R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : SideMask6.accepts R9.reg = true := by decide +kernel
#time theorem pair9 : SideMask6.paired R9.reg P M R9.P R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 8 params R10.reg R10.source := by decide +kernel
#time theorem pos10 : Weight.positive R10.source = true := by decide +kernel
#time theorem lo10 : Weight.lo R10.reg Weight.Disk3.reg R9.P R10.P = true := by decide +kernel
#time theorem hi10 : Weight.hi R10.reg Weight.Disk3.reg R9.M R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : replay 8 params R11.reg R11.source := by decide +kernel
#time theorem pos11 : Weight.positive R11.source = true := by decide +kernel
#time theorem lo11 : Weight.lo R11.reg Weight.Disk3.reg P R11.P = true := by decide +kernel
#time theorem hi11 : Weight.hi R11.reg Weight.Disk3.reg M R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : SideMask6.accepts R12.reg = true := by decide +kernel
#time theorem pair12 : SideMask6.paired R12.reg P M R12.P R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : replay 8 params R13.reg R13.source := by decide +kernel
#time theorem pos13 : Weight.positive R13.source = true := by decide +kernel
#time theorem lo13 : Weight.lo R13.reg Weight.Disk3.reg R12.P R13.P = true := by decide +kernel
#time theorem hi13 : Weight.hi R13.reg Weight.Disk3.reg R12.M R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : SideMask6.accepts R14.reg = true := by decide +kernel
#time theorem pair14 : SideMask6.paired R14.reg P M R14.P R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : replay 8 params R15.reg R15.source := by decide +kernel
#time theorem pos15 : Weight.positive R15.source = true := by decide +kernel
#time theorem lo15 : Weight.lo R15.reg Weight.Disk3.reg R14.P R15.P = true := by decide +kernel
#time theorem hi15 : Weight.hi R15.reg Weight.Disk3.reg R14.M R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem pair16 : SideMask6.paired R16.reg P M R16.P R16.M = true := by decide +kernel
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
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.M52
