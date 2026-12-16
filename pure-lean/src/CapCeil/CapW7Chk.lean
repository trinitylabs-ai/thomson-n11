import CapCeil.CapW7WProof
import CapCeil.CapW7Support
namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Thomson.Cap55 (legS)
open Thomson.Cap7 (cstOK2)

theorem all_wchks_ok : checkWSpecsZ W S_W wSpecs = true := polynomials_ok

theorem wchk_0 : W.getD 0 [] = one3 :=
  checkWSpecsZ_plain all_wchks_ok 0 _ (by decide) rfl
theorem wchk_1 : W.getD 1 [] = [((0, 0, 0), 1), ((1, 0, 0), 1)] :=
  checkWSpecsZ_plain all_wchks_ok 1 _ (by decide) rfl
theorem wchk_2 : W.getD 2 [] = [((0, 0, 0), 1), ((1, 0, 0), -1)] :=
  checkWSpecsZ_plain all_wchks_ok 2 _ (by decide) rfl
theorem wchk_3 : W.getD 3 [] = [((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)] :=
  checkWSpecsZ_plain all_wchks_ok 3 _ (by decide) rfl
theorem wchk_4 : W.getD 4 [] = [((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)] :=
  checkWSpecsZ_plain all_wchks_ok 4 _ (by decide) rfl
theorem wchk_5 : W.getD 5 [] = [((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)] :=
  checkWSpecsZ_plain all_wchks_ok 5 _ (by decide) rfl
theorem wchk_6 : W.getD 6 [] = (uvt sc 0 0 2).det :=
  checkWSpecsZ_plain all_wchks_ok 6 _ (by decide) rfl
theorem wchk_7 : W.getD 7 [] = (uvt sc 0 1 3).det :=
  checkWSpecsZ_plain all_wchks_ok 7 _ (by decide) rfl
theorem wchk_8 : W.getD 8 [] = (uvt sc 1 1 4).det :=
  checkWSpecsZ_plain all_wchks_ok 8 _ (by decide) rfl
theorem wchk_9 : W.getD 9 [] = (uvt sc 2 2 2).det :=
  checkWSpecsZ_plain all_wchks_ok 9 _ (by decide) rfl
theorem wchk_10 : W.getD 10 [] = linN [(1, (uvt sc 0 1 3).u), (-1, (uvt sc 0 1 3).v)] :=
  checkWSpecsZ_plain all_wchks_ok 10 _ (by decide) rfl
theorem wchk_11 : W.getD 11 [] = mulN (linN [(1, one3), (-1, [((1, 0, 0), 1)])]) (linN [(1, one3), (-1, [((0, 1, 0), 1)])]) :=
  checkWSpecsZ_plain all_wchks_ok 11 _ (by decide) rfl
theorem wchk_12 : W.getD 12 [] = mulN (linN [(1, one3), (-1, [((1, 0, 0), 1)])]) (linN [(1, one3), (1, [((0, 1, 0), 1)])]) :=
  checkWSpecsZ_plain all_wchks_ok 12 _ (by decide) rfl
theorem wchk_13 : W.getD 13 [] = mulN (linN [(1, one3), (1, [((1, 0, 0), 1)])]) (linN [(1, one3), (-1, [((0, 1, 0), 1)])]) :=
  checkWSpecsZ_plain all_wchks_ok 13 _ (by decide) rfl
theorem wchk_14 : W.getD 14 [] = mulN (linN [(1, one3), (1, [((1, 0, 0), 1)])]) (linN [(1, one3), (1, [((0, 1, 0), 1)])]) :=
  checkWSpecsZ_plain all_wchks_ok 14 _ (by decide) rfl
theorem wchk_15 : W.getD 15 [] = linN [(4, mulN (uvt sc 0 0 2).u (uvt sc 0 0 2).u), (-1, one3), (-3, (uvt sc 0 0 2).t)] :=
  checkWSpecsZ_plain all_wchks_ok 15 _ (by decide) rfl
theorem wchk_16 : W.getD 16 [] = linN [(1, (uvt sc 2 2 2).det), (-((5735759 / 10000000 : ℚ) ^ 2), triD_cs (uvt sc 2 2 2))] :=
  checkWSpecsZ_plain all_wchks_ok 16 _ (by decide) rfl
theorem wchk_17 : W.getD 17 [] = linN [(-1, (uvt sc 2 2 2).det), ((23933 / 40000 : ℚ) ^ 2, triD_cs (uvt sc 2 2 2))] :=
  checkWSpecsZ_plain all_wchks_ok 17 _ (by decide) rfl
theorem wchk_18 : W.getD 18 [] = linN [(1, one3), (1, (uvt sc 2 2 2).t), (-1, (uvt sc 2 2 2).u), (-1, (uvt sc 2 2 2).v)] :=
  checkWSpecsZ_plain all_wchks_ok 18 _ (by decide) rfl
theorem wchk_19 : W.getD 19 [] = powN (uvt sc 0 0 2).su 1 :=
  checkWSpecsZ_plain all_wchks_ok 19 _ (by decide) rfl
theorem wchk_20 : W.getD 20 [] = powN (uvt sc 0 0 2).su 2 :=
  checkWSpecsZ_powStep all_wchks_ok 20 19 1 0xb5e620f480000 ((uvt sc 0 0 2).su) wchk_19 (by decide) rfl
theorem wchk_21 : W.getD 21 [] = powN (uvt sc 0 0 2).su 3 :=
  checkWSpecsZ_powStep all_wchks_ok 21 20 2 0xb5e620f480000 ((uvt sc 0 0 2).su) wchk_20 (by decide) rfl
theorem wchk_22 : W.getD 22 [] = powN (uvt sc 0 0 2).su 4 :=
  checkWSpecsZ_powStep all_wchks_ok 22 21 3 0xb5e620f480000 ((uvt sc 0 0 2).su) wchk_21 (by decide) rfl
theorem wchk_23 : W.getD 23 [] = powN (uvt sc 0 0 2).su 5 :=
  checkWSpecsZ_powStep all_wchks_ok 23 22 4 0xb5e620f480000 ((uvt sc 0 0 2).su) wchk_22 (by decide) rfl
theorem wchk_24 : W.getD 24 [] = powN (uvt sc 0 0 2).su 6 :=
  checkWSpecsZ_powStep all_wchks_ok 24 23 5 0xb5e620f480000 ((uvt sc 0 0 2).su) wchk_23 (by decide) rfl
theorem wchk_25 : W.getD 25 [] = powN (uvt sc 1 1 4).su 1 :=
  checkWSpecsZ_plain all_wchks_ok 25 _ (by decide) rfl
theorem wchk_26 : W.getD 26 [] = powN (uvt sc 1 1 4).su 2 :=
  checkWSpecsZ_powStep all_wchks_ok 26 25 1 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_25 (by decide) rfl
theorem wchk_27 : W.getD 27 [] = powN (uvt sc 1 1 4).su 3 :=
  checkWSpecsZ_powStep all_wchks_ok 27 26 2 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_26 (by decide) rfl
theorem wchk_28 : W.getD 28 [] = powN (uvt sc 1 1 4).su 4 :=
  checkWSpecsZ_powStep all_wchks_ok 28 27 3 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_27 (by decide) rfl
theorem wchk_29 : W.getD 29 [] = powN (uvt sc 1 1 4).su 5 :=
  checkWSpecsZ_powStep all_wchks_ok 29 28 4 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_28 (by decide) rfl
theorem wchk_30 : W.getD 30 [] = powN (uvt sc 1 1 4).su 6 :=
  checkWSpecsZ_powStep all_wchks_ok 30 29 5 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_29 (by decide) rfl
theorem wchk_31 : W.getD 31 [] = (uvt sc 0 0 2).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 31 _ (by decide) rfl
theorem wchk_32 : W.getD 32 [] = (uvt sc 0 0 2).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 32 31 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_31 (by decide) rfl
theorem wchk_33 : W.getD 33 [] = (uvt sc 0 0 2).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 33 1 31 32 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_31 wchk_32 (by decide) rfl
theorem wchk_34 : W.getD 34 [] = (uvt sc 0 0 2).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 34 2 32 33 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_32 wchk_33 (by decide) rfl
theorem wchk_35 : W.getD 35 [] = (uvt sc 0 0 2).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 35 3 33 34 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_33 wchk_34 (by decide) rfl
theorem wchk_36 : W.getD 36 [] = (uvt sc 0 0 2).q 6 :=
  checkWSpecsZ_qStep all_wchks_ok 36 4 34 35 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_34 wchk_35 (by decide) rfl
theorem wchk_37 : W.getD 37 [] = (uvt sc 0 1 3).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 37 _ (by decide) rfl
theorem wchk_38 : W.getD 38 [] = (uvt sc 0 1 3).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 38 37 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_37 (by decide) rfl
theorem wchk_39 : W.getD 39 [] = (uvt sc 0 1 3).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 39 1 37 38 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_37 wchk_38 (by decide) rfl
theorem wchk_40 : W.getD 40 [] = (uvt sc 0 1 3).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 40 2 38 39 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_38 wchk_39 (by decide) rfl
theorem wchk_41 : W.getD 41 [] = (uvt sc 0 1 3).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 41 3 39 40 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_39 wchk_40 (by decide) rfl
theorem wchk_42 : W.getD 42 [] = (uvt sc 0 1 3).q 6 :=
  checkWSpecsZ_qStep all_wchks_ok 42 4 40 41 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_40 wchk_41 (by decide) rfl
theorem wchk_43 : W.getD 43 [] = (uvt sc 1 1 4).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 43 _ (by decide) rfl
theorem wchk_44 : W.getD 44 [] = (uvt sc 1 1 4).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 44 43 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_43 (by decide) rfl
theorem wchk_45 : W.getD 45 [] = (uvt sc 1 1 4).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 45 1 43 44 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_43 wchk_44 (by decide) rfl
theorem wchk_46 : W.getD 46 [] = (uvt sc 1 1 4).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 46 2 44 45 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_44 wchk_45 (by decide) rfl
theorem wchk_47 : W.getD 47 [] = (uvt sc 1 1 4).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 47 3 45 46 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_45 wchk_46 (by decide) rfl
theorem wchk_48 : W.getD 48 [] = (uvt sc 1 1 4).q 6 :=
  checkWSpecsZ_qStep all_wchks_ok 48 4 46 47 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_46 wchk_47 (by decide) rfl
theorem wchk_49 : W.getD 49 [] = (uvtPBB sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 49 _ (by decide) rfl
theorem wchk_50 : W.getD 50 [] = (uvtPBB sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 50 49 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) wchk_49 (by decide) rfl
theorem wchk_51 : W.getD 51 [] = (uvtPBB sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 51 1 49 50 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) wchk_49 wchk_50 (by decide) rfl
theorem wchk_52 : W.getD 52 [] = (uvtPBO sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 52 _ (by decide) rfl
theorem wchk_53 : W.getD 53 [] = (uvtPBO sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 53 52 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) wchk_52 (by decide) rfl
theorem wchk_54 : W.getD 54 [] = (uvtPBO sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 54 1 52 53 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) wchk_52 wchk_53 (by decide) rfl
theorem wchk_55 : W.getD 55 [] = (uvtPOB sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 55 _ (by decide) rfl
theorem wchk_56 : W.getD 56 [] = (uvtPOB sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 56 55 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) wchk_55 (by decide) rfl
theorem wchk_57 : W.getD 57 [] = (uvtPOB sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 57 1 55 56 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) wchk_55 wchk_56 (by decide) rfl
theorem wchk_58 : W.getD 58 [] = (uvtPOO sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 58 _ (by decide) rfl
theorem wchk_59 : W.getD 59 [] = (uvtPOO sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 59 58 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) wchk_58 (by decide) rfl
theorem wchk_60 : W.getD 60 [] = (uvtPOO sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 60 1 58 59 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) wchk_58 wchk_59 (by decide) rfl
theorem wchk_61 : W.getD 61 [] = (uvtQyzx sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 61 _ (by decide) rfl
theorem wchk_62 : W.getD 62 [] = (uvtQyzx sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 62 61 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) wchk_61 (by decide) rfl
theorem wchk_63 : W.getD 63 [] = (uvtQyzx sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 63 1 61 62 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) wchk_61 wchk_62 (by decide) rfl
theorem wchk_64 : W.getD 64 [] = (uvtQxzy sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 64 _ (by decide) rfl
theorem wchk_65 : W.getD 65 [] = (uvtQxzy sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 65 64 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) wchk_64 (by decide) rfl
theorem wchk_66 : W.getD 66 [] = (uvtQxzy sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 66 1 64 65 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) wchk_64 wchk_65 (by decide) rfl
theorem wchk_67 : W.getD 67 [] = (uvt sc 2 2 2).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 67 _ (by decide) rfl
theorem wchk_68 : W.getD 68 [] = (uvt sc 2 2 2).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 68 67 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) wchk_67 (by decide) rfl
theorem wchk_69 : W.getD 69 [] = (uvt sc 2 2 2).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 69 1 67 68 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) wchk_67 wchk_68 (by decide) rfl
theorem wchk_70 : W.getD 70 [] = powN (uvtT2 sc).su 1 :=
  checkWSpecsZ_plain all_wchks_ok 70 _ (by decide) rfl
theorem wchk_71 : W.getD 71 [] = powN (uvtT2 sc).su 2 :=
  checkWSpecsZ_powStep all_wchks_ok 71 70 1 0xb5e620f480000 ((uvtT2 sc).su) wchk_70 (by decide) rfl
theorem wchk_72 : W.getD 72 [] = powN (uvtT2 sc).su 3 :=
  checkWSpecsZ_powStep all_wchks_ok 72 71 2 0xb5e620f480000 ((uvtT2 sc).su) wchk_71 (by decide) rfl

end Thomson.CapW7
