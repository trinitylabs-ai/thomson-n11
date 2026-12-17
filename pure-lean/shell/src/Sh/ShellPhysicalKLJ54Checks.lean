import ShellPhysicalKLJ54
namespace Thomson.PackedShell.J54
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
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 14092862 false Broad54.source) := by decide +kernel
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
#time theorem lo2 : Reserve.lo R2.reg P R2.P = true := by decide +kernel
#time theorem hi2 : Reserve.hi R2.reg M R2.M = true := by decide +kernel
#time theorem reg3 : valid R3.reg = true := by decide +kernel
#time theorem rows3 : replay 6 params R3.reg R3.source := by decide +kernel
#time theorem lo3 : Reserve.lo R3.reg R2.P R3.P = true := by decide +kernel
#time theorem hi3 : Reserve.hi R3.reg R2.M R3.M = true := by decide +kernel
#time theorem reg4 : valid R4.reg = true := by decide +kernel
#time theorem rows4 : replay 6 params R4.reg R4.source := by decide +kernel
#time theorem lo4 : Reserve.lo R4.reg R3.P R4.P = true := by decide +kernel
#time theorem hi4 : Reserve.hi R4.reg R3.M R4.M = true := by decide +kernel
#time theorem reg5 : valid R5.reg = true := by decide +kernel
#time theorem rows5 : replay 6 params R5.reg R5.source := by decide +kernel
#time theorem lo5 : Reserve.lo R5.reg R4.P R5.P = true := by decide +kernel
#time theorem hi5 : Reserve.hi R5.reg R4.M R5.M = true := by decide +kernel
#time theorem reg6 : valid R6.reg = true := by decide +kernel
#time theorem rows6 : replay 6 params R6.reg R6.source := by decide +kernel
#time theorem lo6 : Reserve.lo R6.reg P R6.P = true := by decide +kernel
#time theorem hi6 : Reserve.hi R6.reg M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : replay 6 params R7.reg R7.source := by decide +kernel
#time theorem lo7 : Reserve.lo R7.reg P R7.P = true := by decide +kernel
#time theorem hi7 : Reserve.hi R7.reg M R7.M = true := by decide +kernel
#time theorem reg8 : valid R8.reg = true := by decide +kernel
#time theorem rows8 : replay 6 params R8.reg R8.source := by decide +kernel
#time theorem lo8 : Reserve.lo R8.reg R7.P R8.P = true := by decide +kernel
#time theorem hi8 : Reserve.hi R8.reg R7.M R8.M = true := by decide +kernel
#time theorem reg9 : valid R9.reg = true := by decide +kernel
#time theorem rows9 : replay 6 params R9.reg R9.source := by decide +kernel
#time theorem lo9 : Reserve.lo R9.reg R8.P R9.P = true := by decide +kernel
#time theorem hi9 : Reserve.hi R9.reg R8.M R9.M = true := by decide +kernel
#time theorem reg10 : valid R10.reg = true := by decide +kernel
#time theorem rows10 : replay 6 params R10.reg R10.source := by decide +kernel
#time theorem lo10 : Reserve.lo R10.reg P R10.P = true := by decide +kernel
#time theorem hi10 : Reserve.hi R10.reg M R10.M = true := by decide +kernel
#time theorem reg11 : valid R11.reg = true := by decide +kernel
#time theorem rows11 : replay 6 params R11.reg R11.source := by decide +kernel
#time theorem lo11 : Reserve.lo R11.reg R10.P R11.P = true := by decide +kernel
#time theorem hi11 : Reserve.hi R11.reg R10.M R11.M = true := by decide +kernel
#time theorem reg12 : valid R12.reg = true := by decide +kernel
#time theorem rows12 : replay 6 params R12.reg R12.source := by decide +kernel
#time theorem lo12 : Reserve.lo R12.reg R11.P R12.P = true := by decide +kernel
#time theorem hi12 : Reserve.hi R12.reg R11.M R12.M = true := by decide +kernel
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
#time theorem lo16 : Reserve.lo R16.reg R15.P R16.P = true := by decide +kernel
#time theorem hi16 : Reserve.hi R16.reg R15.M R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : replay 6 params R17.reg R17.source := by decide +kernel
#time theorem lo17 : Reserve.lo R17.reg R16.P R17.P = true := by decide +kernel
#time theorem hi17 : Reserve.hi R17.reg R16.M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : replay 6 params R18.reg R18.source := by decide +kernel
#time theorem lo18 : Reserve.lo R18.reg P R18.P = true := by decide +kernel
#time theorem hi18 : Reserve.hi R18.reg M R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 6 params R19.reg R19.source := by decide +kernel
#time theorem lo19 : Reserve.lo R19.reg P R19.P = true := by decide +kernel
#time theorem hi19 : Reserve.hi R19.reg M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : replay 6 params R20.reg R20.source := by decide +kernel
#time theorem lo20 : Reserve.lo R20.reg P R20.P = true := by decide +kernel
#time theorem hi20 : Reserve.hi R20.reg M R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : replay 6 params R21.reg R21.source := by decide +kernel
#time theorem lo21 : Reserve.lo R21.reg R20.P R21.P = true := by decide +kernel
#time theorem hi21 : Reserve.hi R21.reg R20.M R21.M = true := by decide +kernel
#time theorem reg22 : valid R22.reg = true := by decide +kernel
#time theorem rows22 : replay 6 params R22.reg R22.source := by decide +kernel
#time theorem lo22 : Reserve.lo R22.reg R21.P R22.P = true := by decide +kernel
#time theorem hi22 : Reserve.hi R22.reg R21.M R22.M = true := by decide +kernel
#time theorem reg23 : valid R23.reg = true := by decide +kernel
#time theorem rows23 : replay 6 params R23.reg R23.source := by decide +kernel
#time theorem lo23 : Reserve.lo R23.reg P R23.P = true := by decide +kernel
#time theorem hi23 : Reserve.hi R23.reg M R23.M = true := by decide +kernel
#time theorem reg24 : valid R24.reg = true := by decide +kernel
#time theorem rows24 : replay 6 params R24.reg R24.source := by decide +kernel
#time theorem lo24 : Reserve.lo R24.reg R23.P R24.P = true := by decide +kernel
#time theorem hi24 : Reserve.hi R24.reg R23.M R24.M = true := by decide +kernel
#time theorem reg25 : valid R25.reg = true := by decide +kernel
#time theorem rows25 : replay 6 params R25.reg R25.source := by decide +kernel
#time theorem lo25 : Reserve.lo R25.reg R24.P R25.P = true := by decide +kernel
#time theorem hi25 : Reserve.hi R25.reg R24.M R25.M = true := by decide +kernel
#time theorem reg26 : valid R26.reg = true := by decide +kernel
#time theorem rows26 : replay 6 params R26.reg R26.source := by decide +kernel
#time theorem lo26 : Reserve.lo R26.reg P R26.P = true := by decide +kernel
#time theorem hi26 : Reserve.hi R26.reg M R26.M = true := by decide +kernel
#time theorem reg27 : valid R27.reg = true := by decide +kernel
#time theorem rows27 : replay 6 params R27.reg R27.source := by decide +kernel
#time theorem lo27 : Reserve.lo R27.reg R26.P R27.P = true := by decide +kernel
#time theorem hi27 : Reserve.hi R27.reg R26.M R27.M = true := by decide +kernel
#time theorem reg28 : valid R28.reg = true := by decide +kernel
#time theorem rows28 : replay 6 params R28.reg R28.source := by decide +kernel
#time theorem lo28 : Reserve.lo R28.reg R27.P R28.P = true := by decide +kernel
#time theorem hi28 : Reserve.hi R28.reg R27.M R28.M = true := by decide +kernel
#time theorem reg29 : valid R29.reg = true := by decide +kernel
#time theorem rows29 : replay 6 params R29.reg R29.source := by decide +kernel
#time theorem lo29 : Reserve.lo R29.reg P R29.P = true := by decide +kernel
#time theorem hi29 : Reserve.hi R29.reg M R29.M = true := by decide +kernel
#time theorem reg30 : valid R30.reg = true := by decide +kernel
#time theorem rows30 : replay 6 params R30.reg R30.source := by decide +kernel
#time theorem lo30 : Reserve.lo R30.reg R29.P R30.P = true := by decide +kernel
#time theorem hi30 : Reserve.hi R30.reg R29.M R30.M = true := by decide +kernel
#time theorem reg31 : valid R31.reg = true := by decide +kernel
#time theorem rows31 : replay 6 params R31.reg R31.source := by decide +kernel
#time theorem lo31 : Reserve.lo R31.reg R30.P R31.P = true := by decide +kernel
#time theorem hi31 : Reserve.hi R31.reg R30.M R31.M = true := by decide +kernel
#time theorem reg32 : valid R32.reg = true := by decide +kernel
#time theorem rows32 : replay 6 params R32.reg R32.source := by decide +kernel
#time theorem lo32 : Reserve.lo R32.reg P R32.P = true := by decide +kernel
#time theorem hi32 : Reserve.hi R32.reg M R32.M = true := by decide +kernel
#time theorem reg33 : valid R33.reg = true := by decide +kernel
#time theorem rows33 : replay 6 params R33.reg R33.source := by decide +kernel
#time theorem lo33 : Reserve.lo R33.reg R32.P R33.P = true := by decide +kernel
#time theorem hi33 : Reserve.hi R33.reg R32.M R33.M = true := by decide +kernel
#time theorem reg34 : valid R34.reg = true := by decide +kernel
#time theorem rows34 : replay 6 params R34.reg R34.source := by decide +kernel
#time theorem lo34 : Reserve.lo R34.reg R33.P R34.P = true := by decide +kernel
#time theorem hi34 : Reserve.hi R34.reg R33.M R34.M = true := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.J54
