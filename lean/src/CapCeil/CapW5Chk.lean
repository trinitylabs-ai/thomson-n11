import CapCeil.CapW5Data

/-! # Covering radius w5: scheme & polynomial checks (`native_decide`) -/

namespace Thomson.CapW5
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

theorem cst0 : cstOK2 sc 0 (1203629 / 2000000 : ℚ) (1210589 / 2000000 : ℚ) := by native_decide
theorem cst1 : cstOK2 sc 1 (-1) (1210589 / 2000000 : ℚ) := by native_decide
theorem cst2 : cstOK2 sc 2 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem cst3 : cstOK2 sc 3 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem cst4 : cstOK2 sc 4 (-1) (283449 / 500000 : ℚ) := by native_decide
theorem hr2 : (0 : ℚ) < (sc.cst 2).2.1 := by native_decide
theorem lim1 : (1 : ℚ) ≤ limT := by native_decide
theorem hw_box : ∀ g < 5, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
    1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT := by native_decide
theorem claim_eq : cert.claim = 1268667434239 / 31250000000 := by native_decide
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
theorem wchk_16 : W.getD 16 [] = linN [(1, (uvt sc 2 2 2).det), (-((1203629 / 2000000 : ℚ) ^ 2), triD_cs (uvt sc 2 2 2))] := by native_decide
theorem wchk_17 : W.getD 17 [] = linN [(-1, (uvt sc 2 2 2).det), ((1210589 / 2000000 : ℚ) ^ 2, triD_cs (uvt sc 2 2 2))] := by native_decide
theorem wchk_18 : W.getD 18 [] = linN [(1, one3), (1, (uvt sc 2 2 2).t), (-1, (uvt sc 2 2 2).u), (-1, (uvt sc 2 2 2).v)] := by native_decide
theorem wchk_19 : W.getD 19 [] = powN (uvt sc 0 0 2).su 1 := by native_decide
theorem wchk_20 : W.getD 20 [] = powN (uvt sc 0 0 2).su 2 := by native_decide
theorem wchk_21 : W.getD 21 [] = powN (uvt sc 0 0 2).su 3 := by native_decide
theorem wchk_22 : W.getD 22 [] = powN (uvt sc 0 0 2).su 4 := by native_decide
theorem wchk_23 : W.getD 23 [] = powN (uvt sc 0 0 2).su 5 := by native_decide
theorem wchk_24 : W.getD 24 [] = powN (uvt sc 0 0 2).su 6 := by native_decide
theorem wchk_25 : W.getD 25 [] = powN (uvt sc 1 1 4).su 1 := by native_decide
theorem wchk_26 : W.getD 26 [] = powN (uvt sc 1 1 4).su 2 := by native_decide
theorem wchk_27 : W.getD 27 [] = powN (uvt sc 1 1 4).su 3 := by native_decide
theorem wchk_28 : W.getD 28 [] = powN (uvt sc 1 1 4).su 4 := by native_decide
theorem wchk_29 : W.getD 29 [] = powN (uvt sc 1 1 4).su 5 := by native_decide
theorem wchk_30 : W.getD 30 [] = powN (uvt sc 1 1 4).su 6 := by native_decide
theorem wchk_31 : W.getD 31 [] = (uvt sc 0 0 2).q 1 := by native_decide
theorem wchk_32 : W.getD 32 [] = (uvt sc 0 0 2).q 2 := by native_decide
theorem wchk_33 : W.getD 33 [] = (uvt sc 0 0 2).q 3 := by native_decide
theorem wchk_34 : W.getD 34 [] = (uvt sc 0 0 2).q 4 := by native_decide
theorem wchk_35 : W.getD 35 [] = (uvt sc 0 0 2).q 5 := by native_decide
theorem wchk_36 : W.getD 36 [] = (uvt sc 0 0 2).q 6 := by native_decide
theorem wchk_37 : W.getD 37 [] = (uvt sc 0 1 3).q 1 := by native_decide
theorem wchk_38 : W.getD 38 [] = (uvt sc 0 1 3).q 2 := by native_decide
theorem wchk_39 : W.getD 39 [] = (uvt sc 0 1 3).q 3 := by native_decide
theorem wchk_40 : W.getD 40 [] = (uvt sc 0 1 3).q 4 := by native_decide
theorem wchk_41 : W.getD 41 [] = (uvt sc 0 1 3).q 5 := by native_decide
theorem wchk_42 : W.getD 42 [] = (uvt sc 0 1 3).q 6 := by native_decide
theorem wchk_43 : W.getD 43 [] = (uvt sc 1 1 4).q 1 := by native_decide
theorem wchk_44 : W.getD 44 [] = (uvt sc 1 1 4).q 2 := by native_decide
theorem wchk_45 : W.getD 45 [] = (uvt sc 1 1 4).q 3 := by native_decide
theorem wchk_46 : W.getD 46 [] = (uvt sc 1 1 4).q 4 := by native_decide
theorem wchk_47 : W.getD 47 [] = (uvt sc 1 1 4).q 5 := by native_decide
theorem wchk_48 : W.getD 48 [] = (uvt sc 1 1 4).q 6 := by native_decide
theorem wchk_49 : W.getD 49 [] = (uvtPBB sc).q 1 := by native_decide
theorem wchk_50 : W.getD 50 [] = (uvtPBB sc).q 2 := by native_decide
theorem wchk_51 : W.getD 51 [] = (uvtPBB sc).q 3 := by native_decide
theorem wchk_52 : W.getD 52 [] = (uvtPBO sc).q 1 := by native_decide
theorem wchk_53 : W.getD 53 [] = (uvtPBO sc).q 2 := by native_decide
theorem wchk_54 : W.getD 54 [] = (uvtPBO sc).q 3 := by native_decide
theorem wchk_55 : W.getD 55 [] = (uvtPOB sc).q 1 := by native_decide
theorem wchk_56 : W.getD 56 [] = (uvtPOB sc).q 2 := by native_decide
theorem wchk_57 : W.getD 57 [] = (uvtPOB sc).q 3 := by native_decide
theorem wchk_58 : W.getD 58 [] = (uvtPOO sc).q 1 := by native_decide
theorem wchk_59 : W.getD 59 [] = (uvtPOO sc).q 2 := by native_decide
theorem wchk_60 : W.getD 60 [] = (uvtPOO sc).q 3 := by native_decide
theorem wchk_61 : W.getD 61 [] = (uvtQyzx sc).q 1 := by native_decide
theorem wchk_62 : W.getD 62 [] = (uvtQyzx sc).q 2 := by native_decide
theorem wchk_63 : W.getD 63 [] = (uvtQyzx sc).q 3 := by native_decide
theorem wchk_64 : W.getD 64 [] = (uvtQxzy sc).q 1 := by native_decide
theorem wchk_65 : W.getD 65 [] = (uvtQxzy sc).q 2 := by native_decide
theorem wchk_66 : W.getD 66 [] = (uvtQxzy sc).q 3 := by native_decide
theorem wchk_67 : W.getD 67 [] = (uvt sc 2 2 2).q 1 := by native_decide
theorem wchk_68 : W.getD 68 [] = (uvt sc 2 2 2).q 2 := by native_decide
theorem wchk_69 : W.getD 69 [] = (uvt sc 2 2 2).q 3 := by native_decide
theorem wchk_70 : W.getD 70 [] = powN (uvtT2 sc).su 1 := by native_decide
theorem wchk_71 : W.getD 71 [] = powN (uvtT2 sc).su 2 := by native_decide
theorem wchk_72 : W.getD 72 [] = powN (uvtT2 sc).su 3 := by native_decide

end Thomson.CapW5
