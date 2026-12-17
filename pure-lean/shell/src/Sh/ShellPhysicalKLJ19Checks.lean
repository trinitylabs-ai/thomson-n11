import ShellPhysicalKLJ19
namespace Thomson.PackedShell.J19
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 19) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 14092862 false Broad19.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 14092862 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : replay 6 params R0.reg R0.source := by decide +kernel
#time theorem lo0 : Reserve.lo R0.reg P R0.P = true := by decide +kernel
#time theorem hi0 : Reserve.hi R0.reg M R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : replay 6 params R1.reg R1.source := by decide +kernel
#time theorem lo1 : Reserve.lo R1.reg R0.P R1.P = true := by decide +kernel
#time theorem hi1 : Reserve.hi R1.reg R0.M R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : replay 6 params R2.reg R2.source := by decide +kernel
#time theorem lo2 : Reserve.lo R2.reg R1.P R2.P = true := by decide +kernel
#time theorem hi2 : Reserve.hi R2.reg R1.M R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : replay 6 params R3.reg R3.source := by decide +kernel
#time theorem lo3 : Reserve.lo R3.reg P R3.P = true := by decide +kernel
#time theorem hi3 : Reserve.hi R3.reg M R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : replay 6 params R4.reg R4.source := by decide +kernel
#time theorem lo4 : Reserve.lo R4.reg P R4.P = true := by decide +kernel
#time theorem hi4 : Reserve.hi R4.reg M R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : replay 6 params R5.reg R5.source := by decide +kernel
#time theorem lo5 : Reserve.lo R5.reg P R5.P = true := by decide +kernel
#time theorem hi5 : Reserve.hi R5.reg M R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : replay 6 params R6.reg R6.source := by decide +kernel
#time theorem lo6 : Reserve.lo R6.reg P R6.P = true := by decide +kernel
#time theorem hi6 : Reserve.hi R6.reg M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : replay 6 params R7.reg R7.source := by decide +kernel
#time theorem lo7 : Reserve.lo R7.reg R6.P R7.P = true := by decide +kernel
#time theorem hi7 : Reserve.hi R7.reg R6.M R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : replay 6 params R8.reg R8.source := by decide +kernel
#time theorem lo8 : Reserve.lo R8.reg P R8.P = true := by decide +kernel
#time theorem hi8 : Reserve.hi R8.reg M R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : replay 8 params R9.reg R9.source := by decide +kernel
#time theorem pos9 : Weight.positive R9.source = true := by decide +kernel
#time theorem lo9 : Weight.lo R9.reg Weight.Disk3.reg P R9.P = true := by decide +kernel
#time theorem hi9 : Weight.hi R9.reg Weight.Disk3.reg M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 6 params R10.reg R10.source := by decide +kernel
#time theorem lo10 : Reserve.lo R10.reg P R10.P = true := by decide +kernel
#time theorem hi10 : Reserve.hi R10.reg M R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : replay 6 params R11.reg R11.source := by decide +kernel
#time theorem lo11 : Reserve.lo R11.reg P R11.P = true := by decide +kernel
#time theorem hi11 : Reserve.hi R11.reg M R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : replay 6 params R12.reg R12.source := by decide +kernel
#time theorem lo12 : Reserve.lo R12.reg P R12.P = true := by decide +kernel
#time theorem hi12 : Reserve.hi R12.reg M R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : replay 6 params R13.reg R13.source := by decide +kernel
#time theorem lo13 : Reserve.lo R13.reg R12.P R13.P = true := by decide +kernel
#time theorem hi13 : Reserve.hi R13.reg R12.M R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : replay 6 params R14.reg R14.source := by decide +kernel
#time theorem lo14 : Reserve.lo R14.reg R13.P R14.P = true := by decide +kernel
#time theorem hi14 : Reserve.hi R14.reg R13.M R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : replay 6 params R15.reg R15.source := by decide +kernel
#time theorem lo15 : Reserve.lo R15.reg P R15.P = true := by decide +kernel
#time theorem hi15 : Reserve.hi R15.reg M R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : replay 6 params R16.reg R16.source := by decide +kernel
#time theorem lo16 : Reserve.lo R16.reg P R16.P = true := by decide +kernel
#time theorem hi16 : Reserve.hi R16.reg M R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : replay 6 params R17.reg R17.source := by decide +kernel
#time theorem lo17 : Reserve.lo R17.reg R16.P R17.P = true := by decide +kernel
#time theorem hi17 : Reserve.hi R17.reg R16.M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : replay 6 params R18.reg R18.source := by decide +kernel
#time theorem lo18 : Reserve.lo R18.reg R17.P R18.P = true := by decide +kernel
#time theorem hi18 : Reserve.hi R18.reg R17.M R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 6 params R19.reg R19.source := by decide +kernel
#time theorem lo19 : Reserve.lo R19.reg P R19.P = true := by decide +kernel
#time theorem hi19 : Reserve.hi R19.reg M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 6 params R20.reg R20.source := by decide +kernel
#time theorem lo20 : Reserve.lo R20.reg R19.P R20.P = true := by decide +kernel
#time theorem hi20 : Reserve.hi R20.reg R19.M R20.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.J19
