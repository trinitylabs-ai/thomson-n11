import ShellPhysicalKLL03
namespace Thomson.PackedShell.L03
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 3) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 15099495 false Broad03.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 15099495 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : replay 6 params R0.reg R0.source := by decide +kernel
#time theorem lo0 : Reserve.lo R0.reg P R0.P = true := by decide +kernel
#time theorem hi0 : Reserve.hi R0.reg M R0.M = true := by decide +kernel
#time theorem reg1 : valid R1.reg = true := by decide +kernel
#time theorem rows1 : replay 8 params R1.reg R1.source := by decide +kernel
#time theorem pos1 : Weight.positive R1.source = true := by decide +kernel
#time theorem lo1 : Weight.lo R1.reg Weight.Disk3.reg R0.P R1.P = true := by decide +kernel
#time theorem hi1 : Weight.hi R1.reg Weight.Disk3.reg R0.M R1.M = true := by decide +kernel
#time theorem reg2 : valid R2.reg = true := by decide +kernel
#time theorem rows2 : replay 6 params R2.reg R2.source := by decide +kernel
#time theorem lo2 : Reserve.lo R2.reg P R2.P = true := by decide +kernel
#time theorem hi2 : Reserve.hi R2.reg M R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : replay 8 params R3.reg R3.source := by decide +kernel
#time theorem pos3 : Weight.positive R3.source = true := by decide +kernel
#time theorem lo3 : Weight.lo R3.reg Weight.Disk3.reg R2.P R3.P = true := by decide +kernel
#time theorem hi3 : Weight.hi R3.reg Weight.Disk3.reg R2.M R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : replay 6 params R4.reg R4.source := by decide +kernel
#time theorem lo4 : Reserve.lo R4.reg P R4.P = true := by decide +kernel
#time theorem hi4 : Reserve.hi R4.reg M R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : replay 6 params R5.reg R5.source := by decide +kernel
#time theorem lo5 : Reserve.lo R5.reg P R5.P = true := by decide +kernel
#time theorem hi5 : Reserve.hi R5.reg M R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : replay 8 params R6.reg R6.source := by decide +kernel
#time theorem pos6 : Weight.positive R6.source = true := by decide +kernel
#time theorem lo6 : Weight.lo R6.reg Weight.Disk3.reg R5.P R6.P = true := by decide +kernel
#time theorem hi6 : Weight.hi R6.reg Weight.Disk3.reg R5.M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : replay 6 params R7.reg R7.source := by decide +kernel
#time theorem lo7 : Reserve.lo R7.reg P R7.P = true := by decide +kernel
#time theorem hi7 : Reserve.hi R7.reg M R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : replay 6 params R8.reg R8.source := by decide +kernel
#time theorem lo8 : Reserve.lo R8.reg P R8.P = true := by decide +kernel
#time theorem hi8 : Reserve.hi R8.reg M R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : replay 6 params R9.reg R9.source := by decide +kernel
#time theorem lo9 : Reserve.lo R9.reg P R9.P = true := by decide +kernel
#time theorem hi9 : Reserve.hi R9.reg M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 8 params R10.reg R10.source := by decide +kernel
#time theorem pos10 : Weight.positive R10.source = true := by decide +kernel
#time theorem lo10 : Weight.lo R10.reg Weight.Disk3.reg R9.P R10.P = true := by decide +kernel
#time theorem hi10 : Weight.hi R10.reg Weight.Disk3.reg R9.M R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : replay 6 params R11.reg R11.source := by decide +kernel
#time theorem lo11 : Reserve.lo R11.reg P R11.P = true := by decide +kernel
#time theorem hi11 : Reserve.hi R11.reg M R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : replay 8 params R12.reg R12.source := by decide +kernel
#time theorem pos12 : Weight.positive R12.source = true := by decide +kernel
#time theorem lo12 : Weight.lo R12.reg Weight.Disk3.reg R11.P R12.P = true := by decide +kernel
#time theorem hi12 : Weight.hi R12.reg Weight.Disk3.reg R11.M R12.M = true := by decide +kernel
#time theorem reg13 : valid R13.reg = true := by decide +kernel
#time theorem rows13 : replay 6 params R13.reg R13.source := by decide +kernel
#time theorem lo13 : Reserve.lo R13.reg P R13.P = true := by decide +kernel
#time theorem hi13 : Reserve.hi R13.reg M R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : replay 8 params R14.reg R14.source := by decide +kernel
#time theorem pos14 : Weight.positive R14.source = true := by decide +kernel
#time theorem lo14 : Weight.lo R14.reg Weight.Disk3.reg R13.P R14.P = true := by decide +kernel
#time theorem hi14 : Weight.hi R14.reg Weight.Disk3.reg R13.M R14.M = true := by decide +kernel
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
#time theorem lo17 : Reserve.lo R17.reg P R17.P = true := by decide +kernel
#time theorem hi17 : Reserve.hi R17.reg M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : replay 8 params R18.reg R18.source := by decide +kernel
#time theorem pos18 : Weight.positive R18.source = true := by decide +kernel
#time theorem lo18 : Weight.lo R18.reg Weight.Disk3.reg R17.P R18.P = true := by decide +kernel
#time theorem hi18 : Weight.hi R18.reg Weight.Disk3.reg R17.M R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 6 params R19.reg R19.source := by decide +kernel
#time theorem lo19 : Reserve.lo R19.reg P R19.P = true := by decide +kernel
#time theorem hi19 : Reserve.hi R19.reg M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 8 params R20.reg R20.source := by decide +kernel
#time theorem pos20 : Weight.positive R20.source = true := by decide +kernel
#time theorem lo20 : Weight.lo R20.reg Weight.Disk3.reg R19.P R20.P = true := by decide +kernel
#time theorem hi20 : Weight.hi R20.reg Weight.Disk3.reg R19.M R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : replay 6 params R21.reg R21.source := by decide +kernel
#time theorem lo21 : Reserve.lo R21.reg P R21.P = true := by decide +kernel
#time theorem hi21 : Reserve.hi R21.reg M R21.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.L03
