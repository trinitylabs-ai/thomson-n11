import CapCeil.CapW0Data
import CapCeil.CapHighDefs

/-! # Covering radius w0: scheme & polynomial checks (`native_decide`) -/

namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Thomson.Cap55 (legS)
open Thomson.Cap7 (cstOK2)

theorem sc3 : SC3 sc where
  ng := rfl
  isG := rfl
  pa := rfl
  pb := rfl
  sy := rfl
  D := by native_decide
  hm := by native_decide
  mA := by native_decide
  cst3 := by native_decide
  cst4 := by native_decide
  pos := by native_decide
  keys := by native_decide

theorem cst0 : cstOK2 sc 0 (619093 / 1000000 : ℚ) (6225151 / 10000000 : ℚ) := by native_decide
theorem cst1 : cstOK2 sc 1 (-1) (6225151 / 10000000 : ℚ) := by native_decide
theorem cst2 : cstOK2 sc 2 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem cst3 : cstOK2 sc 3 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem cst4 : cstOK2 sc 4 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem hr2 : (0 : ℚ) < (sc.cst 2).2.1 := by native_decide
theorem hc2_eq : (sc.cst 2).1 = cM := by native_decide
theorem hr2_eq : (sc.cst 2).2.1 = rM := by native_decide
theorem lim1 : (1 : ℚ) ≤ limT := by native_decide
theorem hw_box : ∀ g < 5, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
    1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT := by native_decide
theorem claim_eq : cert.claim = 40596624728557 / 1000000000000 := by native_decide
theorem wA_ok : ∀ l < 12, ∀ m < l + 1, 0 ≤ Thomson.CapHigh.wA l m := by native_decide
theorem wchk_0 : W.getD 0 [] = one3 := by native_decide
theorem wchk_1 : W.getD 1 [] = [((0, 0, 0), 1), ((1, 0, 0), 1)] := by native_decide
theorem wchk_2 : W.getD 2 [] = [((0, 0, 0), 1), ((1, 0, 0), -1)] := by native_decide
theorem wchk_3 : W.getD 3 [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)] := by native_decide
theorem wchk_4 : W.getD 4 [] = [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)] := by native_decide
theorem wchk_5 : W.getD 5 [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)] := by native_decide
theorem wchk_6 : W.getD 6 [] = (uvt sc 0 0 2).det := by native_decide
theorem wchk_7 : W.getD 7 [] = (uvt sc 0 1 3).det := by native_decide
theorem wchk_8 : W.getD 8 [] = (uvt sc 1 1 4).det := by native_decide
theorem wchk_9 : W.getD 9 [] = (uvt sc 2 2 2).det := by native_decide
theorem wchk_10 : W.getD 10 [] = linN [(1, (uvt sc 0 1 3).u), (-1, (uvt sc 0 1 3).v)] := by native_decide
theorem wchk_11 : W.getD 11 [] = mulN (linN [(1, one3), (-1, [((1, 0, 0), 1)])]) (linN [(1, one3), (-1, [((0, 1, 0), 1)])]) := by native_decide
theorem wchk_12 : W.getD 12 [] = mulN (linN [(1, one3), (-1, [((1, 0, 0), 1)])]) (linN [(1, one3), (1, [((0, 1, 0), 1)])]) := by native_decide
theorem wchk_13 : W.getD 13 [] = mulN (linN [(1, one3), (1, [((1, 0, 0), 1)])]) (linN [(1, one3), (-1, [((0, 1, 0), 1)])]) := by native_decide
theorem wchk_14 : W.getD 14 [] = mulN (linN [(1, one3), (1, [((1, 0, 0), 1)])]) (linN [(1, one3), (1, [((0, 1, 0), 1)])]) := by native_decide
theorem wchk_15 : W.getD 15 [] = linN [(4, mulN (uvt sc 0 0 2).u (uvt sc 0 0 2).u), (-1, one3), (-3, (uvt sc 0 0 2).t)] := by native_decide
theorem wchk_16 : W.getD 16 [] = linN [(1, (uvt sc 2 2 2).det), (-((619093 / 1000000 : ℚ) ^ 2), triD_cs (uvt sc 2 2 2))] := by native_decide
theorem wchk_17 : W.getD 17 [] = linN [(-1, (uvt sc 2 2 2).det), ((6225151 / 10000000 : ℚ) ^ 2, triD_cs (uvt sc 2 2 2))] := by native_decide
theorem wchk_18 : W.getD 18 [] = linN [(1, one3), (1, (uvt sc 2 2 2).t), (-1, (uvt sc 2 2 2).u), (-1, (uvt sc 2 2 2).v)] := by native_decide
theorem wchk_19 : W.getD 19 [] = powN (uvt sc 0 0 2).su 1 := by native_decide
theorem wchk_20 : W.getD 20 [] = powN (uvt sc 0 0 2).su 2 := by native_decide
theorem wchk_21 : W.getD 21 [] = powN (uvt sc 0 0 2).su 3 := by native_decide
theorem wchk_22 : W.getD 22 [] = powN (uvt sc 0 0 2).su 4 := by native_decide
theorem wchk_23 : W.getD 23 [] = powN (uvt sc 0 0 2).su 5 := by native_decide
theorem wchk_24 : W.getD 24 [] = powN (uvt sc 0 0 2).su 6 := by native_decide
theorem wchk_25 : W.getD 25 [] = powN (uvt sc 0 0 2).su 7 := by native_decide
theorem wchk_26 : W.getD 26 [] = powN (uvt sc 1 1 4).su 1 := by native_decide
theorem wchk_27 : W.getD 27 [] = powN (uvt sc 1 1 4).su 2 := by native_decide
theorem wchk_28 : W.getD 28 [] = powN (uvt sc 1 1 4).su 3 := by native_decide
theorem wchk_29 : W.getD 29 [] = powN (uvt sc 1 1 4).su 4 := by native_decide
theorem wchk_30 : W.getD 30 [] = powN (uvt sc 1 1 4).su 5 := by native_decide
theorem wchk_31 : W.getD 31 [] = powN (uvt sc 1 1 4).su 6 := by native_decide
theorem wchk_32 : W.getD 32 [] = powN (uvt sc 1 1 4).su 7 := by native_decide
theorem wchk_33 : W.getD 33 [] = (uvt sc 0 0 2).q 1 := by native_decide
theorem wchk_34 : W.getD 34 [] = (uvt sc 0 0 2).q 2 := by native_decide
theorem wchk_35 : W.getD 35 [] = (uvt sc 0 0 2).q 3 := by native_decide
theorem wchk_36 : W.getD 36 [] = (uvt sc 0 0 2).q 4 := by native_decide
theorem wchk_37 : W.getD 37 [] = (uvt sc 0 0 2).q 5 := by native_decide
theorem wchk_38 : W.getD 38 [] = (uvt sc 0 0 2).q 6 := by native_decide
theorem wchk_39 : W.getD 39 [] = (uvt sc 0 0 2).q 7 := by native_decide
theorem wchk_40 : W.getD 40 [] = (uvt sc 0 1 3).q 1 := by native_decide
theorem wchk_41 : W.getD 41 [] = (uvt sc 0 1 3).q 2 := by native_decide
theorem wchk_42 : W.getD 42 [] = (uvt sc 0 1 3).q 3 := by native_decide
theorem wchk_43 : W.getD 43 [] = (uvt sc 0 1 3).q 4 := by native_decide
theorem wchk_44 : W.getD 44 [] = (uvt sc 0 1 3).q 5 := by native_decide
theorem wchk_45 : W.getD 45 [] = (uvt sc 0 1 3).q 6 := by native_decide
theorem wchk_46 : W.getD 46 [] = (uvt sc 0 1 3).q 7 := by native_decide
theorem wchk_47 : W.getD 47 [] = (uvt sc 1 1 4).q 1 := by native_decide
theorem wchk_48 : W.getD 48 [] = (uvt sc 1 1 4).q 2 := by native_decide
theorem wchk_49 : W.getD 49 [] = (uvt sc 1 1 4).q 3 := by native_decide
theorem wchk_50 : W.getD 50 [] = (uvt sc 1 1 4).q 4 := by native_decide
theorem wchk_51 : W.getD 51 [] = (uvt sc 1 1 4).q 5 := by native_decide
theorem wchk_52 : W.getD 52 [] = (uvt sc 1 1 4).q 6 := by native_decide
theorem wchk_53 : W.getD 53 [] = (uvt sc 1 1 4).q 7 := by native_decide
theorem wchk_54 : W.getD 54 [] = (uvtPBB sc).q 1 := by native_decide
theorem wchk_55 : W.getD 55 [] = (uvtPBB sc).q 2 := by native_decide
theorem wchk_56 : W.getD 56 [] = (uvtPBB sc).q 3 := by native_decide
theorem wchk_57 : W.getD 57 [] = (uvtPBB sc).q 4 := by native_decide
theorem wchk_58 : W.getD 58 [] = (uvtPBB sc).q 5 := by native_decide
theorem wchk_59 : W.getD 59 [] = (uvtPBO sc).q 1 := by native_decide
theorem wchk_60 : W.getD 60 [] = (uvtPBO sc).q 2 := by native_decide
theorem wchk_61 : W.getD 61 [] = (uvtPBO sc).q 3 := by native_decide
theorem wchk_62 : W.getD 62 [] = (uvtPBO sc).q 4 := by native_decide
theorem wchk_63 : W.getD 63 [] = (uvtPBO sc).q 5 := by native_decide
theorem wchk_64 : W.getD 64 [] = (uvtPOB sc).q 1 := by native_decide
theorem wchk_65 : W.getD 65 [] = (uvtPOB sc).q 2 := by native_decide
theorem wchk_66 : W.getD 66 [] = (uvtPOB sc).q 3 := by native_decide
theorem wchk_67 : W.getD 67 [] = (uvtPOB sc).q 4 := by native_decide
theorem wchk_68 : W.getD 68 [] = (uvtPOB sc).q 5 := by native_decide
theorem wchk_69 : W.getD 69 [] = (uvtPOO sc).q 1 := by native_decide
theorem wchk_70 : W.getD 70 [] = (uvtPOO sc).q 2 := by native_decide
theorem wchk_71 : W.getD 71 [] = (uvtPOO sc).q 3 := by native_decide
theorem wchk_72 : W.getD 72 [] = (uvtPOO sc).q 4 := by native_decide
theorem wchk_73 : W.getD 73 [] = (uvtPOO sc).q 5 := by native_decide
theorem wchk_74 : W.getD 74 [] = (uvtQyzx sc).q 1 := by native_decide
theorem wchk_75 : W.getD 75 [] = (uvtQyzx sc).q 2 := by native_decide
theorem wchk_76 : W.getD 76 [] = (uvtQyzx sc).q 3 := by native_decide
theorem wchk_77 : W.getD 77 [] = (uvtQyzx sc).q 4 := by native_decide
theorem wchk_78 : W.getD 78 [] = (uvtQyzx sc).q 5 := by native_decide
theorem wchk_79 : W.getD 79 [] = (uvtQxzy sc).q 1 := by native_decide
theorem wchk_80 : W.getD 80 [] = (uvtQxzy sc).q 2 := by native_decide
theorem wchk_81 : W.getD 81 [] = (uvtQxzy sc).q 3 := by native_decide
theorem wchk_82 : W.getD 82 [] = (uvtQxzy sc).q 4 := by native_decide
theorem wchk_83 : W.getD 83 [] = (uvtQxzy sc).q 5 := by native_decide
theorem wchk_84 : W.getD 84 [] = (uvt sc 2 2 2).q 1 := by native_decide
theorem wchk_85 : W.getD 85 [] = (uvt sc 2 2 2).q 2 := by native_decide
theorem wchk_86 : W.getD 86 [] = (uvt sc 2 2 2).q 3 := by native_decide
theorem wchk_87 : W.getD 87 [] = (uvt sc 2 2 2).q 4 := by native_decide
theorem wchk_88 : W.getD 88 [] = (uvt sc 2 2 2).q 5 := by native_decide
theorem wchk_89 : W.getD 89 [] = powN (uvtT2 sc).su 1 := by native_decide
theorem wchk_90 : W.getD 90 [] = powN (uvtT2 sc).su 2 := by native_decide
theorem wchk_91 : W.getD 91 [] = powN (uvtT2 sc).su 3 := by native_decide
theorem wchk_92 : W.getD 92 [] = powN (uvtT2 sc).su 4 := by native_decide
theorem wchk_93 : W.getD 93 [] = powN (uvtT2 sc).su 5 := by native_decide
theorem wchk_94 : W.getD 94 [] = (legS (crd3 sc 0 0) 1).1 := by native_decide
theorem wchk_95 : W.getD 95 [] = (legS (crd3 sc 0 0) 2).1 := by native_decide
theorem wchk_96 : W.getD 96 [] = (legS (crd3 sc 0 0) 3).1 := by native_decide
theorem wchk_97 : W.getD 97 [] = (legS (crd3 sc 0 0) 4).1 := by native_decide
theorem wchk_98 : W.getD 98 [] = (legS (crd3 sc 0 0) 5).1 := by native_decide
theorem wchk_99 : W.getD 99 [] = (legS (crd3 sc 0 0) 6).1 := by native_decide
theorem wchk_100 : W.getD 100 [] = (legS (crd3 sc 0 0) 7).1 := by native_decide
theorem wchk_101 : W.getD 101 [] = (legS (crd3 sc 0 0) 8).1 := by native_decide
theorem wchk_102 : W.getD 102 [] = (legS (crd3 sc 0 0) 9).1 := by native_decide
theorem wchk_103 : W.getD 103 [] = (legS (crd3 sc 0 0) 10).1 := by native_decide
theorem wchk_104 : W.getD 104 [] = (legS (crd3 sc 0 0) 11).1 := by native_decide
theorem wchk_105 : W.getD 105 [] = (legS (crd3 sc 1 0) 1).1 := by native_decide
theorem wchk_106 : W.getD 106 [] = (legS (crd3 sc 1 0) 2).1 := by native_decide
theorem wchk_107 : W.getD 107 [] = (legS (crd3 sc 1 0) 3).1 := by native_decide
theorem wchk_108 : W.getD 108 [] = (legS (crd3 sc 1 0) 4).1 := by native_decide
theorem wchk_109 : W.getD 109 [] = (legS (crd3 sc 1 0) 5).1 := by native_decide
theorem wchk_110 : W.getD 110 [] = (legS (crd3 sc 1 0) 6).1 := by native_decide
theorem wchk_111 : W.getD 111 [] = (legS (crd3 sc 1 0) 7).1 := by native_decide
theorem wchk_112 : W.getD 112 [] = (legS (crd3 sc 1 0) 8).1 := by native_decide
theorem wchk_113 : W.getD 113 [] = (legS (crd3 sc 1 0) 9).1 := by native_decide
theorem wchk_114 : W.getD 114 [] = (legS (crd3 sc 1 0) 10).1 := by native_decide
theorem wchk_115 : W.getD 115 [] = (legS (crd3 sc 1 0) 11).1 := by native_decide
theorem wchk_116 : W.getD 116 [] = (legS (crd3 sc 2 2) 1).1 := by native_decide
theorem wchk_117 : W.getD 117 [] = (legS (crd3 sc 2 2) 2).1 := by native_decide
theorem wchk_118 : W.getD 118 [] = (legS (crd3 sc 2 2) 3).1 := by native_decide
theorem wchk_119 : W.getD 119 [] = (legS (crd3 sc 2 2) 4).1 := by native_decide
theorem wchk_120 : W.getD 120 [] = (legS (crd3 sc 2 2) 5).1 := by native_decide
theorem wchk_121 : W.getD 121 [] = (legS (crd3 sc 2 2) 6).1 := by native_decide
theorem wchk_122 : W.getD 122 [] = (legS (crd3 sc 2 2) 7).1 := by native_decide
theorem wchk_123 : W.getD 123 [] = (legS (crd3 sc 2 2) 8).1 := by native_decide
theorem wchk_124 : W.getD 124 [] = (legS (crd3 sc 2 2) 9).1 := by native_decide
theorem wchk_125 : W.getD 125 [] = (legS (crd3 sc 2 2) 10).1 := by native_decide
theorem wchk_126 : W.getD 126 [] = (legS (crd3 sc 2 2) 11).1 := by native_decide
theorem wchk_127 : W.getD 127 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 12)) := by native_decide
theorem wchk_128 : W.getD 128 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 12)) := by native_decide
theorem wchk_129 : W.getD 129 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 11)) := by native_decide
theorem wchk_130 : W.getD 130 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 11)) := by native_decide
theorem wchk_131 : W.getD 131 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 10)) := by native_decide
theorem wchk_132 : W.getD 132 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 10)) := by native_decide
theorem wchk_133 : W.getD 133 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 9)) := by native_decide
theorem wchk_134 : W.getD 134 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 9)) := by native_decide
theorem wchk_135 : W.getD 135 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 8)) := by native_decide
theorem wchk_136 : W.getD 136 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 8)) := by native_decide
theorem wchk_137 : W.getD 137 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 7)) := by native_decide
theorem wchk_138 : W.getD 138 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 7)) := by native_decide
theorem wchk_139 : W.getD 139 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 12)) := by native_decide
theorem wchk_140 : W.getD 140 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 12)) := by native_decide
theorem wchk_141 : W.getD 141 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 11)) := by native_decide
theorem wchk_142 : W.getD 142 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 11)) := by native_decide
theorem wchk_143 : W.getD 143 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 10)) := by native_decide
theorem wchk_144 : W.getD 144 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 10)) := by native_decide
theorem wchk_145 : W.getD 145 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 9)) := by native_decide
theorem wchk_146 : W.getD 146 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 9)) := by native_decide
theorem wchk_147 : W.getD 147 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 8)) := by native_decide
theorem wchk_148 : W.getD 148 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 8)) := by native_decide
theorem wchk_149 : W.getD 149 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 7)) := by native_decide
theorem wchk_150 : W.getD 150 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 7)) := by native_decide
theorem wchk_151 : W.getD 151 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).u), (1, (uvt sc 0 0 2).v)]) (tou3 ch1 13)) := by native_decide
theorem wchk_152 : W.getD 152 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (1, (uvt sc 0 1 3).v)]) (tou3 ch1 13)) := by native_decide
theorem wchk_153 : W.getD 153 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).u), (1, (uvt sc 1 1 4).v)]) (tou3 ch1 13)) := by native_decide
theorem wchk_154 : W.getD 154 [] = nrm3 (dirPoly sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (1)) := by native_decide
theorem wchk_155 : W.getD 155 [] = nrm3 (dirPoly sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (1)) := by native_decide
theorem wchk_156 : W.getD 156 [] = nrm3 (dirPoly sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (1)) := by native_decide
theorem wchk_157 : W.getD 157 [] = nrm3 (dirPoly sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (-1)) := by native_decide
theorem wchk_158 : W.getD 158 [] = nrm3 (dirPoly sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (-1)) := by native_decide
theorem wchk_159 : W.getD 159 [] = nrm3 (dirPoly sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (-1)) := by native_decide
theorem nn_ok0 : partsOK (supp3 sc nt) W ps_nn0 = true := by native_decide
theorem nn_ok1 : partsOK (supp3 sc nt) W ps_nn1 = true := by native_decide
theorem nn_ok2 : partsOK (supp3 sc nt) W ps_nn2 = true := by native_decide
theorem nn_ok3 : partsOK (supp3 sc nt) W ps_nn3 = true := by native_decide
theorem nn_ok4 : partsOK (supp3 sc nt) W ps_nn4 = true := by native_decide
theorem nn_ok5 : partsOK (supp3 sc nt) W ps_nn5 = true := by native_decide
theorem nn_ok6 : partsOK (supp3 sc nt) W ps_nn6 = true := by native_decide
theorem nn_ok7 : partsOK (supp3 sc nt) W ps_nn7 = true := by native_decide
theorem nn_ok8 : partsOK (supp3 sc nt) W ps_nn8 = true := by native_decide
theorem nn_ok9 : partsOK (supp3 sc nt) W ps_nn9 = true := by native_decide
theorem nn_ok10 : partsOK (supp3 sc nt) W ps_nn10 = true := by native_decide
theorem nn_ok11 : partsOK (supp3 sc nt) W ps_nn11 = true := by native_decide
theorem nn_ok12 : partsOK (supp3 sc nt) W ps_nn12 = true := by native_decide
theorem nn_ok13 : partsOK (supp3 sc nt) W ps_nn13 = true := by native_decide
theorem nn_ok14 : partsOK (supp3 sc nt) W ps_nn14 = true := by native_decide
theorem nn_ok15 : partsOK (supp3 sc nt) W ps_nn15 = true := by native_decide
theorem nn_ok16 : partsOK (supp3 sc nt) W ps_nn16 = true := by native_decide
theorem nn_ok17 : partsOK (supp3 sc nt) W ps_nn17 = true := by native_decide
theorem nn_ok18 : partsOK (supp3 sc nt) W ps_nn18 = true := by native_decide
theorem nn_ok19 : partsOK (supp3 sc nt) W ps_nn19 = true := by native_decide
theorem nn_ok20 : partsOK (supp3 sc nt) W ps_nn20 = true := by native_decide
theorem nn_ok21 : partsOK (supp3 sc nt) W ps_nn21 = true := by native_decide
theorem nn_ok22 : partsOK (supp3 sc nt) W ps_nn22 = true := by native_decide
theorem nn_ok23 : partsOK (supp3 sc nt) W ps_nn23 = true := by native_decide
theorem nn_ok24 : partsOK (supp3 sc nt) W ps_nn24 = true := by native_decide
theorem nn_ok25 : partsOK (supp3 sc nt) W ps_nn25 = true := by native_decide
theorem nn_ok26 : partsOK (supp3 sc nt) W ps_nn26 = true := by native_decide
theorem nn_ok27 : partsOK (supp3 sc nt) W ps_nn27 = true := by native_decide

end Thomson.CapW0
