import SideSupport6
import ShellPhysicalKLM35
namespace Thomson.PackedShell.M35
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
#time theorem exact_angles : verified (Thomson.Frame33.KL.pick 35) params := by decide +kernel
#time theorem exact_source : replay 6 params q (Horizon.lowerTree 16106128 false Broad35.source) := by decide +kernel
#time theorem exact_jet : replay 8 params neg (Horizon.lowerTree 16106128 true jet) := by decide +kernel
#time theorem reg0 : valid R0.reg = true := by decide +kernel
#time theorem rows0 : SideMask6.accepts R0.reg = true := by decide +kernel
#time theorem lo0 : Reserve.lo R0.reg P R0.P = true := by decide +kernel
#time theorem hi0 : Reserve.hi R0.reg M R0.M = true := by decide +kernel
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
#time theorem rows6 : replay 8 params R6.reg R6.source := by decide +kernel
#time theorem pos6 : Weight.positive R6.source = true := by decide +kernel
#time theorem lo6 : Weight.lo R6.reg Weight.Disk3.reg R5.P R6.P = true := by decide +kernel
#time theorem hi6 : Weight.hi R6.reg Weight.Disk3.reg R5.M R6.M = true := by decide +kernel
#time theorem reg7 : valid R7.reg = true := by decide +kernel
#time theorem rows7 : SideMask6.accepts R7.reg = true := by decide +kernel
#time theorem lo7 : Reserve.lo R7.reg P R7.P = true := by decide +kernel
#time theorem hi7 : Reserve.hi R7.reg M R7.M = true := by decide +kernel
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
#time theorem rows13 : SideMask6.accepts R13.reg = true := by decide +kernel
#time theorem lo13 : Reserve.lo R13.reg R12.P R13.P = true := by decide +kernel
#time theorem hi13 : Reserve.hi R13.reg R12.M R13.M = true := by decide +kernel
#time theorem reg14 : valid R14.reg = true := by decide +kernel
#time theorem rows14 : replay 8 params R14.reg R14.source := by decide +kernel
#time theorem pos14 : Weight.positive R14.source = true := by decide +kernel
#time theorem lo14 : Weight.lo R14.reg Weight.Disk3.reg R13.P R14.P = true := by decide +kernel
#time theorem hi14 : Weight.hi R14.reg Weight.Disk3.reg R13.M R14.M = true := by decide +kernel
#time theorem reg15 : valid R15.reg = true := by decide +kernel
#time theorem rows15 : SideMask6.accepts R15.reg = true := by decide +kernel
#time theorem lo15 : Reserve.lo R15.reg P R15.P = true := by decide +kernel
#time theorem hi15 : Reserve.hi R15.reg M R15.M = true := by decide +kernel
#time theorem reg16 : valid R16.reg = true := by decide +kernel
#time theorem rows16 : SideMask6.accepts R16.reg = true := by decide +kernel
#time theorem lo16 : Reserve.lo R16.reg R15.P R16.P = true := by decide +kernel
#time theorem hi16 : Reserve.hi R16.reg R15.M R16.M = true := by decide +kernel
#time theorem reg17 : valid R17.reg = true := by decide +kernel
#time theorem rows17 : SideMask6.accepts R17.reg = true := by decide +kernel
#time theorem lo17 : Reserve.lo R17.reg R16.P R17.P = true := by decide +kernel
#time theorem hi17 : Reserve.hi R17.reg R16.M R17.M = true := by decide +kernel
#time theorem reg18 : valid R18.reg = true := by decide +kernel
#time theorem rows18 : SideMask6.accepts R18.reg = true := by decide +kernel
#time theorem lo18 : Reserve.lo R18.reg R17.P R18.P = true := by decide +kernel
#time theorem hi18 : Reserve.hi R18.reg R17.M R18.M = true := by decide +kernel
#time theorem reg19 : valid R19.reg = true := by decide +kernel
#time theorem rows19 : replay 8 params R19.reg R19.source := by decide +kernel
#time theorem pos19 : Weight.positive R19.source = true := by decide +kernel
#time theorem lo19 : Weight.lo R19.reg Weight.Disk3.reg R18.P R19.P = true := by decide +kernel
#time theorem hi19 : Weight.hi R19.reg Weight.Disk3.reg R18.M R19.M = true := by decide +kernel
#time theorem reg20 : valid R20.reg = true := by decide +kernel
#time theorem rows20 : SideMask6.accepts R20.reg = true := by decide +kernel
#time theorem lo20 : Reserve.lo R20.reg P R20.P = true := by decide +kernel
#time theorem hi20 : Reserve.hi R20.reg M R20.M = true := by decide +kernel
#time theorem reg21 : valid R21.reg = true := by decide +kernel
#time theorem rows21 : SideMask6.accepts R21.reg = true := by decide +kernel
#time theorem lo21 : Reserve.lo R21.reg R20.P R21.P = true := by decide +kernel
#time theorem hi21 : Reserve.hi R21.reg R20.M R21.M = true := by decide +kernel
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
#time theorem rows25 : SideMask6.accepts R25.reg = true := by decide +kernel
#time theorem lo25 : Reserve.lo R25.reg R24.P R25.P = true := by decide +kernel
#time theorem hi25 : Reserve.hi R25.reg R24.M R25.M = true := by decide +kernel
#time theorem reg26 : valid R26.reg = true := by decide +kernel
#time theorem rows26 : replay 8 params R26.reg R26.source := by decide +kernel
#time theorem pos26 : Weight.positive R26.source = true := by decide +kernel
#time theorem lo26 : Weight.lo R26.reg Weight.Disk3.reg R25.P R26.P = true := by decide +kernel
#time theorem hi26 : Weight.hi R26.reg Weight.Disk3.reg R25.M R26.M = true := by decide +kernel
#time theorem reg27 : valid R27.reg = true := by decide +kernel
#time theorem rows27 : SideMask6.accepts R27.reg = true := by decide +kernel
#time theorem lo27 : Reserve.lo R27.reg P R27.P = true := by decide +kernel
#time theorem hi27 : Reserve.hi R27.reg M R27.M = true := by decide +kernel
#time theorem reg28 : valid R28.reg = true := by decide +kernel
#time theorem rows28 : SideMask6.accepts R28.reg = true := by decide +kernel
#time theorem lo28 : Reserve.lo R28.reg R27.P R28.P = true := by decide +kernel
#time theorem hi28 : Reserve.hi R28.reg R27.M R28.M = true := by decide +kernel
#time theorem reg29 : valid R29.reg = true := by decide +kernel
#time theorem rows29 : SideMask6.accepts R29.reg = true := by decide +kernel
#time theorem lo29 : Reserve.lo R29.reg P R29.P = true := by decide +kernel
#time theorem hi29 : Reserve.hi R29.reg M R29.M = true := by decide +kernel
#time theorem reg30 : valid R30.reg = true := by decide +kernel
#time theorem rows30 : SideMask6.accepts R30.reg = true := by decide +kernel
#time theorem lo30 : Reserve.lo R30.reg R29.P R30.P = true := by decide +kernel
#time theorem hi30 : Reserve.hi R30.reg R29.M R30.M = true := by decide +kernel
#time theorem reg31 : valid R31.reg = true := by decide +kernel
#time theorem rows31 : SideMask6.accepts R31.reg = true := by decide +kernel
#time theorem lo31 : Reserve.lo R31.reg R30.P R31.P = true := by decide +kernel
#time theorem hi31 : Reserve.hi R31.reg R30.M R31.M = true := by decide +kernel
#time theorem reg32 : valid R32.reg = true := by decide +kernel
#time theorem rows32 : replay 8 params R32.reg R32.source := by decide +kernel
#time theorem pos32 : Weight.positive R32.source = true := by decide +kernel
#time theorem lo32 : Weight.lo R32.reg Weight.Disk3.reg R31.P R32.P = true := by decide +kernel
#time theorem hi32 : Weight.hi R32.reg Weight.Disk3.reg R31.M R32.M = true := by decide +kernel
#time theorem reg33 : valid R33.reg = true := by decide +kernel
#time theorem rows33 : SideMask6.accepts R33.reg = true := by decide +kernel
#time theorem lo33 : Reserve.lo R33.reg P R33.P = true := by decide +kernel
#time theorem hi33 : Reserve.hi R33.reg M R33.M = true := by decide +kernel
#time theorem reg34 : valid R34.reg = true := by decide +kernel
#time theorem rows34 : SideMask6.accepts R34.reg = true := by decide +kernel
#time theorem lo34 : Reserve.lo R34.reg R33.P R34.P = true := by decide +kernel
#time theorem hi34 : Reserve.hi R34.reg R33.M R34.M = true := by decide +kernel
#time theorem reg35 : valid R35.reg = true := by decide +kernel
#time theorem rows35 : SideMask6.accepts R35.reg = true := by decide +kernel
#time theorem lo35 : Reserve.lo R35.reg R34.P R35.P = true := by decide +kernel
#time theorem hi35 : Reserve.hi R35.reg R34.M R35.M = true := by decide +kernel
#time theorem reg36 : valid R36.reg = true := by decide +kernel
#time theorem rows36 : SideMask6.accepts R36.reg = true := by decide +kernel
#time theorem lo36 : Reserve.lo R36.reg R35.P R36.P = true := by decide +kernel
#time theorem hi36 : Reserve.hi R36.reg R35.M R36.M = true := by decide +kernel
#time theorem reg37 : valid R37.reg = true := by decide +kernel
#time theorem rows37 : replay 8 params R37.reg R37.source := by decide +kernel
#time theorem pos37 : Weight.positive R37.source = true := by decide +kernel
#time theorem lo37 : Weight.lo R37.reg Weight.Disk3.reg R36.P R37.P = true := by decide +kernel
#time theorem hi37 : Weight.hi R37.reg Weight.Disk3.reg R36.M R37.M = true := by decide +kernel
#time theorem reg38 : valid R38.reg = true := by decide +kernel
#time theorem rows38 : SideMask6.accepts R38.reg = true := by decide +kernel
#time theorem lo38 : Reserve.lo R38.reg P R38.P = true := by decide +kernel
#time theorem hi38 : Reserve.hi R38.reg M R38.M = true := by decide +kernel
#time theorem reg39 : valid R39.reg = true := by decide +kernel
#time theorem rows39 : SideMask6.accepts R39.reg = true := by decide +kernel
#time theorem lo39 : Reserve.lo R39.reg R38.P R39.P = true := by decide +kernel
#time theorem hi39 : Reserve.hi R39.reg R38.M R39.M = true := by decide +kernel
#time theorem reg40 : valid R40.reg = true := by decide +kernel
#time theorem rows40 : SideMask6.accepts R40.reg = true := by decide +kernel
#time theorem lo40 : Reserve.lo R40.reg R39.P R40.P = true := by decide +kernel
#time theorem hi40 : Reserve.hi R40.reg R39.M R40.M = true := by decide +kernel
#time theorem reg41 : valid R41.reg = true := by decide +kernel
#time theorem rows41 : SideMask6.accepts R41.reg = true := by decide +kernel
#time theorem lo41 : Reserve.lo R41.reg R40.P R41.P = true := by decide +kernel
#time theorem hi41 : Reserve.hi R41.reg R40.M R41.M = true := by decide +kernel
#time theorem reg42 : valid R42.reg = true := by decide +kernel
#time theorem rows42 : replay 8 params R42.reg R42.source := by decide +kernel
#time theorem pos42 : Weight.positive R42.source = true := by decide +kernel
#time theorem lo42 : Weight.lo R42.reg Weight.Disk3.reg R41.P R42.P = true := by decide +kernel
#time theorem hi42 : Weight.hi R42.reg Weight.Disk3.reg R41.M R42.M = true := by decide +kernel
#time theorem diskReplay : replay 8 params Weight.Disk3.reg Weight.Disk3.source := by decide +kernel
#print axioms price_high
#print axioms exact_source
end Thomson.PackedShell.M35
