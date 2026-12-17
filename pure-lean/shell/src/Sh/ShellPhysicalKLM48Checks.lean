import SideSupport6
import ShellPhysicalKLM48
namespace Thomson.PackedShell.M48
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 48) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 16106128 false Broad48.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 16106128 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : replay 8 params R0.reg R0.source := by decide +kernel
#time theorem pos0 : Weight.positive R0.source = true := by decide +kernel
#time theorem lo0 : Weight.lo R0.reg Weight.Disk3.reg P R0.P = true := by decide +kernel
#time theorem hi0 : Weight.hi R0.reg Weight.Disk3.reg M R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : SideMask6.accepts R1.reg = true := by decide +kernel
#time theorem lo1 : Reserve.lo R1.reg P R1.P = true := by decide +kernel
#time theorem hi1 : Reserve.hi R1.reg M R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : SideMask6.accepts R2.reg = true := by decide +kernel
#time theorem lo2 : Reserve.lo R2.reg R1.P R2.P = true := by decide +kernel
#time theorem hi2 : Reserve.hi R2.reg R1.M R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : SideMask6.accepts R3.reg = true := by decide +kernel
#time theorem lo3 : Reserve.lo R3.reg R2.P R3.P = true := by decide +kernel
#time theorem hi3 : Reserve.hi R3.reg R2.M R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : replay 8 params R4.reg R4.source := by decide +kernel
#time theorem pos4 : Weight.positive R4.source = true := by decide +kernel
#time theorem lo4 : Weight.lo R4.reg Weight.Disk3.reg R3.P R4.P = true := by decide +kernel
#time theorem hi4 : Weight.hi R4.reg Weight.Disk3.reg R3.M R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : SideMask6.accepts R5.reg = true := by decide +kernel
#time theorem lo5 : Reserve.lo R5.reg P R5.P = true := by decide +kernel
#time theorem hi5 : Reserve.hi R5.reg M R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : SideMask6.accepts R6.reg = true := by decide +kernel
#time theorem lo6 : Reserve.lo R6.reg R5.P R6.P = true := by decide +kernel
#time theorem hi6 : Reserve.hi R6.reg R5.M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : SideMask6.accepts R7.reg = true := by decide +kernel
#time theorem lo7 : Reserve.lo R7.reg R6.P R7.P = true := by decide +kernel
#time theorem hi7 : Reserve.hi R7.reg R6.M R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : SideMask6.accepts R8.reg = true := by decide +kernel
#time theorem lo8 : Reserve.lo R8.reg R7.P R8.P = true := by decide +kernel
#time theorem hi8 : Reserve.hi R8.reg R7.M R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : SideMask6.accepts R9.reg = true := by decide +kernel
#time theorem lo9 : Reserve.lo R9.reg R8.P R9.P = true := by decide +kernel
#time theorem hi9 : Reserve.hi R9.reg R8.M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 8 params R10.reg R10.source := by decide +kernel
#time theorem pos10 : Weight.positive R10.source = true := by decide +kernel
#time theorem lo10 : Weight.lo R10.reg Weight.Disk3.reg R9.P R10.P = true := by decide +kernel
#time theorem hi10 : Weight.hi R10.reg Weight.Disk3.reg R9.M R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : SideMask6.accepts R11.reg = true := by decide +kernel
#time theorem lo11 : Reserve.lo R11.reg P R11.P = true := by decide +kernel
#time theorem hi11 : Reserve.hi R11.reg M R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : SideMask6.accepts R12.reg = true := by decide +kernel
#time theorem lo12 : Reserve.lo R12.reg R11.P R12.P = true := by decide +kernel
#time theorem hi12 : Reserve.hi R12.reg R11.M R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : replay 8 params R13.reg R13.source := by decide +kernel
#time theorem pos13 : Weight.positive R13.source = true := by decide +kernel
#time theorem lo13 : Weight.lo R13.reg Weight.Disk3.reg R12.P R13.P = true := by decide +kernel
#time theorem hi13 : Weight.hi R13.reg Weight.Disk3.reg R12.M R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : SideMask6.accepts R14.reg = true := by decide +kernel
#time theorem lo14 : Reserve.lo R14.reg P R14.P = true := by decide +kernel
#time theorem hi14 : Reserve.hi R14.reg M R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : replay 8 params R15.reg R15.source := by decide +kernel
#time theorem pos15 : Weight.positive R15.source = true := by decide +kernel
#time theorem lo15 : Weight.lo R15.reg Weight.Disk3.reg R14.P R15.P = true := by decide +kernel
#time theorem hi15 : Weight.hi R15.reg Weight.Disk3.reg R14.M R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem lo16 : Reserve.lo R16.reg P R16.P = true := by decide +kernel
#time theorem hi16 : Reserve.hi R16.reg M R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : replay 8 params R17.reg R17.source := by decide +kernel
#time theorem pos17 : Weight.positive R17.source = true := by decide +kernel
#time theorem lo17 : Weight.lo R17.reg Weight.Disk3.reg R16.P R17.P = true := by decide +kernel
#time theorem hi17 : Weight.hi R17.reg Weight.Disk3.reg R16.M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem lo18 : Reserve.lo R18.reg P R18.P = true := by decide +kernel
#time theorem hi18 : Reserve.hi R18.reg M R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : SideMask6.accepts R19.reg = true := by decide +kernel
#time theorem lo19 : Reserve.lo R19.reg R18.P R19.P = true := by decide +kernel
#time theorem hi19 : Reserve.hi R19.reg R18.M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 8 params R20.reg R20.source := by decide +kernel
#time theorem pos20 : Weight.positive R20.source = true := by decide +kernel
#time theorem lo20 : Weight.lo R20.reg Weight.Disk3.reg R19.P R20.P = true := by decide +kernel
#time theorem hi20 : Weight.hi R20.reg Weight.Disk3.reg R19.M R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : SideMask6.accepts R21.reg = true := by decide +kernel
#time theorem lo21 : Reserve.lo R21.reg P R21.P = true := by decide +kernel
#time theorem hi21 : Reserve.hi R21.reg M R21.M = true := by decide +kernel
#time theorem reg22 : valid R22.reg = true := by decide +kernel
#time theorem rows22 : replay 8 params R22.reg R22.source := by decide +kernel
#time theorem pos22 : Weight.positive R22.source = true := by decide +kernel
#time theorem lo22 : Weight.lo R22.reg Weight.Disk3.reg R21.P R22.P = true := by decide +kernel
#time theorem hi22 : Weight.hi R22.reg Weight.Disk3.reg R21.M R22.M = true := by decide +kernel
#time theorem reg23 : valid R23.reg = true := by decide +kernel
#time theorem rows23 : SideMask6.accepts R23.reg = true := by decide +kernel
#time theorem lo23 : Reserve.lo R23.reg P R23.P = true := by decide +kernel
#time theorem hi23 : Reserve.hi R23.reg M R23.M = true := by decide +kernel
#time theorem reg24 : valid R24.reg = true := by decide +kernel
#time theorem rows24 : SideMask6.accepts R24.reg = true := by decide +kernel
#time theorem lo24 : Reserve.lo R24.reg R23.P R24.P = true := by decide +kernel
#time theorem hi24 : Reserve.hi R24.reg R23.M R24.M = true := by decide +kernel
#time theorem reg25 : valid R25.reg = true := by decide +kernel
#time theorem rows25 : replay 8 params R25.reg R25.source := by decide +kernel
#time theorem pos25 : Weight.positive R25.source = true := by decide +kernel
#time theorem lo25 : Weight.lo R25.reg Weight.Disk3.reg R24.P R25.P = true := by decide +kernel
#time theorem hi25 : Weight.hi R25.reg Weight.Disk3.reg R24.M R25.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.M48
