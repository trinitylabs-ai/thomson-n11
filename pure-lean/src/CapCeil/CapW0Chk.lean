import CapCeil.CapW0WProof
import CapCeil.CapW0Support
namespace Thomson.CapW0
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
theorem wchk_16 : W.getD 16 [] = linN [(1, (uvt sc 2 2 2).det), (-((619093 / 1000000 : ℚ) ^ 2), triD_cs (uvt sc 2 2 2))] :=
  checkWSpecsZ_plain all_wchks_ok 16 _ (by decide) rfl
theorem wchk_17 : W.getD 17 [] = linN [(-1, (uvt sc 2 2 2).det), ((6225151 / 10000000 : ℚ) ^ 2, triD_cs (uvt sc 2 2 2))] :=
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
theorem wchk_25 : W.getD 25 [] = powN (uvt sc 0 0 2).su 7 :=
  checkWSpecsZ_powStep all_wchks_ok 25 24 6 0xb5e620f480000 ((uvt sc 0 0 2).su) wchk_24 (by decide) rfl
theorem wchk_26 : W.getD 26 [] = powN (uvt sc 1 1 4).su 1 :=
  checkWSpecsZ_plain all_wchks_ok 26 _ (by decide) rfl
theorem wchk_27 : W.getD 27 [] = powN (uvt sc 1 1 4).su 2 :=
  checkWSpecsZ_powStep all_wchks_ok 27 26 1 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_26 (by decide) rfl
theorem wchk_28 : W.getD 28 [] = powN (uvt sc 1 1 4).su 3 :=
  checkWSpecsZ_powStep all_wchks_ok 28 27 2 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_27 (by decide) rfl
theorem wchk_29 : W.getD 29 [] = powN (uvt sc 1 1 4).su 4 :=
  checkWSpecsZ_powStep all_wchks_ok 29 28 3 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_28 (by decide) rfl
theorem wchk_30 : W.getD 30 [] = powN (uvt sc 1 1 4).su 5 :=
  checkWSpecsZ_powStep all_wchks_ok 30 29 4 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_29 (by decide) rfl
theorem wchk_31 : W.getD 31 [] = powN (uvt sc 1 1 4).su 6 :=
  checkWSpecsZ_powStep all_wchks_ok 31 30 5 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_30 (by decide) rfl
theorem wchk_32 : W.getD 32 [] = powN (uvt sc 1 1 4).su 7 :=
  checkWSpecsZ_powStep all_wchks_ok 32 31 6 0xb5e620f480000 ((uvt sc 1 1 4).su) wchk_31 (by decide) rfl
theorem wchk_33 : W.getD 33 [] = (uvt sc 0 0 2).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 33 _ (by decide) rfl
theorem wchk_34 : W.getD 34 [] = (uvt sc 0 0 2).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 34 33 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_33 (by decide) rfl
theorem wchk_35 : W.getD 35 [] = (uvt sc 0 0 2).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 35 1 33 34 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_33 wchk_34 (by decide) rfl
theorem wchk_36 : W.getD 36 [] = (uvt sc 0 0 2).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 36 2 34 35 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_34 wchk_35 (by decide) rfl
theorem wchk_37 : W.getD 37 [] = (uvt sc 0 0 2).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 37 3 35 36 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_35 wchk_36 (by decide) rfl
theorem wchk_38 : W.getD 38 [] = (uvt sc 0 0 2).q 6 :=
  checkWSpecsZ_qStep all_wchks_ok 38 4 36 37 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_36 wchk_37 (by decide) rfl
theorem wchk_39 : W.getD 39 [] = (uvt sc 0 0 2).q 7 :=
  checkWSpecsZ_qStep all_wchks_ok 39 5 37 38 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) wchk_37 wchk_38 (by decide) rfl
theorem wchk_40 : W.getD 40 [] = (uvt sc 0 1 3).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 40 _ (by decide) rfl
theorem wchk_41 : W.getD 41 [] = (uvt sc 0 1 3).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 41 40 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_40 (by decide) rfl
theorem wchk_42 : W.getD 42 [] = (uvt sc 0 1 3).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 42 1 40 41 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_40 wchk_41 (by decide) rfl
theorem wchk_43 : W.getD 43 [] = (uvt sc 0 1 3).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 43 2 41 42 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_41 wchk_42 (by decide) rfl
theorem wchk_44 : W.getD 44 [] = (uvt sc 0 1 3).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 44 3 42 43 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_42 wchk_43 (by decide) rfl
theorem wchk_45 : W.getD 45 [] = (uvt sc 0 1 3).q 6 :=
  checkWSpecsZ_qStep all_wchks_ok 45 4 43 44 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_43 wchk_44 (by decide) rfl
theorem wchk_46 : W.getD 46 [] = (uvt sc 0 1 3).q 7 :=
  checkWSpecsZ_qStep all_wchks_ok 46 5 44 45 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) wchk_44 wchk_45 (by decide) rfl
theorem wchk_47 : W.getD 47 [] = (uvt sc 1 1 4).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 47 _ (by decide) rfl
theorem wchk_48 : W.getD 48 [] = (uvt sc 1 1 4).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 48 47 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_47 (by decide) rfl
theorem wchk_49 : W.getD 49 [] = (uvt sc 1 1 4).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 49 1 47 48 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_47 wchk_48 (by decide) rfl
theorem wchk_50 : W.getD 50 [] = (uvt sc 1 1 4).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 50 2 48 49 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_48 wchk_49 (by decide) rfl
theorem wchk_51 : W.getD 51 [] = (uvt sc 1 1 4).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 51 3 49 50 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_49 wchk_50 (by decide) rfl
theorem wchk_52 : W.getD 52 [] = (uvt sc 1 1 4).q 6 :=
  checkWSpecsZ_qStep all_wchks_ok 52 4 50 51 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_50 wchk_51 (by decide) rfl
theorem wchk_53 : W.getD 53 [] = (uvt sc 1 1 4).q 7 :=
  checkWSpecsZ_qStep all_wchks_ok 53 5 51 52 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) wchk_51 wchk_52 (by decide) rfl
theorem wchk_54 : W.getD 54 [] = (uvtPBB sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 54 _ (by decide) rfl
theorem wchk_55 : W.getD 55 [] = (uvtPBB sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 55 54 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) wchk_54 (by decide) rfl
theorem wchk_56 : W.getD 56 [] = (uvtPBB sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 56 1 54 55 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) wchk_54 wchk_55 (by decide) rfl
theorem wchk_57 : W.getD 57 [] = (uvtPBB sc).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 57 2 55 56 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) wchk_55 wchk_56 (by decide) rfl
theorem wchk_58 : W.getD 58 [] = (uvtPBB sc).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 58 3 56 57 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) wchk_56 wchk_57 (by decide) rfl
theorem wchk_59 : W.getD 59 [] = (uvtPBO sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 59 _ (by decide) rfl
theorem wchk_60 : W.getD 60 [] = (uvtPBO sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 60 59 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) wchk_59 (by decide) rfl
theorem wchk_61 : W.getD 61 [] = (uvtPBO sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 61 1 59 60 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) wchk_59 wchk_60 (by decide) rfl
theorem wchk_62 : W.getD 62 [] = (uvtPBO sc).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 62 2 60 61 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) wchk_60 wchk_61 (by decide) rfl
theorem wchk_63 : W.getD 63 [] = (uvtPBO sc).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 63 3 61 62 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) wchk_61 wchk_62 (by decide) rfl
theorem wchk_64 : W.getD 64 [] = (uvtPOB sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 64 _ (by decide) rfl
theorem wchk_65 : W.getD 65 [] = (uvtPOB sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 65 64 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) wchk_64 (by decide) rfl
theorem wchk_66 : W.getD 66 [] = (uvtPOB sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 66 1 64 65 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) wchk_64 wchk_65 (by decide) rfl
theorem wchk_67 : W.getD 67 [] = (uvtPOB sc).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 67 2 65 66 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) wchk_65 wchk_66 (by decide) rfl
theorem wchk_68 : W.getD 68 [] = (uvtPOB sc).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 68 3 66 67 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) wchk_66 wchk_67 (by decide) rfl
theorem wchk_69 : W.getD 69 [] = (uvtPOO sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 69 _ (by decide) rfl
theorem wchk_70 : W.getD 70 [] = (uvtPOO sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 70 69 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) wchk_69 (by decide) rfl
theorem wchk_71 : W.getD 71 [] = (uvtPOO sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 71 1 69 70 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) wchk_69 wchk_70 (by decide) rfl
theorem wchk_72 : W.getD 72 [] = (uvtPOO sc).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 72 2 70 71 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) wchk_70 wchk_71 (by decide) rfl
theorem wchk_73 : W.getD 73 [] = (uvtPOO sc).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 73 3 71 72 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) wchk_71 wchk_72 (by decide) rfl
theorem wchk_74 : W.getD 74 [] = (uvtQyzx sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 74 _ (by decide) rfl
theorem wchk_75 : W.getD 75 [] = (uvtQyzx sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 75 74 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) wchk_74 (by decide) rfl
theorem wchk_76 : W.getD 76 [] = (uvtQyzx sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 76 1 74 75 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) wchk_74 wchk_75 (by decide) rfl
theorem wchk_77 : W.getD 77 [] = (uvtQyzx sc).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 77 2 75 76 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) wchk_75 wchk_76 (by decide) rfl
theorem wchk_78 : W.getD 78 [] = (uvtQyzx sc).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 78 3 76 77 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) wchk_76 wchk_77 (by decide) rfl
theorem wchk_79 : W.getD 79 [] = (uvtQxzy sc).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 79 _ (by decide) rfl
theorem wchk_80 : W.getD 80 [] = (uvtQxzy sc).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 80 79 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) wchk_79 (by decide) rfl
theorem wchk_81 : W.getD 81 [] = (uvtQxzy sc).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 81 1 79 80 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) wchk_79 wchk_80 (by decide) rfl
theorem wchk_82 : W.getD 82 [] = (uvtQxzy sc).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 82 2 80 81 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) wchk_80 wchk_81 (by decide) rfl
theorem wchk_83 : W.getD 83 [] = (uvtQxzy sc).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 83 3 81 82 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) wchk_81 wchk_82 (by decide) rfl
theorem wchk_84 : W.getD 84 [] = (uvt sc 2 2 2).q 1 :=
  checkWSpecsZ_plain all_wchks_ok 84 _ (by decide) rfl
theorem wchk_85 : W.getD 85 [] = (uvt sc 2 2 2).q 2 :=
  checkWSpecsZ_q2 all_wchks_ok 85 84 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) wchk_84 (by decide) rfl
theorem wchk_86 : W.getD 86 [] = (uvt sc 2 2 2).q 3 :=
  checkWSpecsZ_qStep all_wchks_ok 86 1 84 85 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) wchk_84 wchk_85 (by decide) rfl
theorem wchk_87 : W.getD 87 [] = (uvt sc 2 2 2).q 4 :=
  checkWSpecsZ_qStep all_wchks_ok 87 2 85 86 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) wchk_85 wchk_86 (by decide) rfl
theorem wchk_88 : W.getD 88 [] = (uvt sc 2 2 2).q 5 :=
  checkWSpecsZ_qStep all_wchks_ok 88 3 86 87 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) wchk_86 wchk_87 (by decide) rfl
theorem wchk_89 : W.getD 89 [] = powN (uvtT2 sc).su 1 :=
  checkWSpecsZ_plain all_wchks_ok 89 _ (by decide) rfl
theorem wchk_90 : W.getD 90 [] = powN (uvtT2 sc).su 2 :=
  checkWSpecsZ_powStep all_wchks_ok 90 89 1 0xb5e620f480000 ((uvtT2 sc).su) wchk_89 (by decide) rfl
theorem wchk_91 : W.getD 91 [] = powN (uvtT2 sc).su 3 :=
  checkWSpecsZ_powStep all_wchks_ok 91 90 2 0xb5e620f480000 ((uvtT2 sc).su) wchk_90 (by decide) rfl
theorem wchk_92 : W.getD 92 [] = powN (uvtT2 sc).su 4 :=
  checkWSpecsZ_powStep all_wchks_ok 92 91 3 0xb5e620f480000 ((uvtT2 sc).su) wchk_91 (by decide) rfl
theorem wchk_93 : W.getD 93 [] = powN (uvtT2 sc).su 5 :=
  checkWSpecsZ_powStep all_wchks_ok 93 92 4 0xb5e620f480000 ((uvtT2 sc).su) wchk_92 (by decide) rfl
theorem wchk_94 : W.getD 94 [] = (legS (crd3 sc 0 0) 1).1 :=
  checkWSpecsZ_plain all_wchks_ok 94 _ (by decide) rfl
theorem wchk_95 : W.getD 95 [] = (legS (crd3 sc 0 0) 2).1 :=
  checkWSpecsZ_leg2 all_wchks_ok 95 94 0x1312d00 (crd3 sc 0 0) wchk_94 (by decide) rfl
theorem wchk_96 : W.getD 96 [] = (legS (crd3 sc 0 0) 3).1 :=
  checkWSpecsZ_legStep all_wchks_ok 96 1 94 95 0x1312d00 (crd3 sc 0 0) wchk_94 wchk_95 (by decide) rfl
theorem wchk_97 : W.getD 97 [] = (legS (crd3 sc 0 0) 4).1 :=
  checkWSpecsZ_legStep all_wchks_ok 97 2 95 96 0x1312d00 (crd3 sc 0 0) wchk_95 wchk_96 (by decide) rfl
theorem wchk_98 : W.getD 98 [] = (legS (crd3 sc 0 0) 5).1 :=
  checkWSpecsZ_legStep all_wchks_ok 98 3 96 97 0x1312d00 (crd3 sc 0 0) wchk_96 wchk_97 (by decide) rfl
theorem wchk_99 : W.getD 99 [] = (legS (crd3 sc 0 0) 6).1 :=
  checkWSpecsZ_legStep all_wchks_ok 99 4 97 98 0x1312d00 (crd3 sc 0 0) wchk_97 wchk_98 (by decide) rfl
theorem wchk_100 : W.getD 100 [] = (legS (crd3 sc 0 0) 7).1 :=
  checkWSpecsZ_legStep all_wchks_ok 100 5 98 99 0x1312d00 (crd3 sc 0 0) wchk_98 wchk_99 (by decide) rfl
theorem wchk_101 : W.getD 101 [] = (legS (crd3 sc 0 0) 8).1 :=
  checkWSpecsZ_legStep all_wchks_ok 101 6 99 100 0x1312d00 (crd3 sc 0 0) wchk_99 wchk_100 (by decide) rfl
theorem wchk_102 : W.getD 102 [] = (legS (crd3 sc 0 0) 9).1 :=
  checkWSpecsZ_legStep all_wchks_ok 102 7 100 101 0x1312d00 (crd3 sc 0 0) wchk_100 wchk_101 (by decide) rfl
theorem wchk_103 : W.getD 103 [] = (legS (crd3 sc 0 0) 10).1 :=
  checkWSpecsZ_legStep all_wchks_ok 103 8 101 102 0x1312d00 (crd3 sc 0 0) wchk_101 wchk_102 (by decide) rfl
theorem wchk_104 : W.getD 104 [] = (legS (crd3 sc 0 0) 11).1 :=
  checkWSpecsZ_legStep all_wchks_ok 104 9 102 103 0x1312d00 (crd3 sc 0 0) wchk_102 wchk_103 (by decide) rfl
theorem wchk_105 : W.getD 105 [] = (legS (crd3 sc 1 0) 1).1 :=
  checkWSpecsZ_plain all_wchks_ok 105 _ (by decide) rfl
theorem wchk_106 : W.getD 106 [] = (legS (crd3 sc 1 0) 2).1 :=
  checkWSpecsZ_leg2 all_wchks_ok 106 105 0x1312d00 (crd3 sc 1 0) wchk_105 (by decide) rfl
theorem wchk_107 : W.getD 107 [] = (legS (crd3 sc 1 0) 3).1 :=
  checkWSpecsZ_legStep all_wchks_ok 107 1 105 106 0x1312d00 (crd3 sc 1 0) wchk_105 wchk_106 (by decide) rfl
theorem wchk_108 : W.getD 108 [] = (legS (crd3 sc 1 0) 4).1 :=
  checkWSpecsZ_legStep all_wchks_ok 108 2 106 107 0x1312d00 (crd3 sc 1 0) wchk_106 wchk_107 (by decide) rfl
theorem wchk_109 : W.getD 109 [] = (legS (crd3 sc 1 0) 5).1 :=
  checkWSpecsZ_legStep all_wchks_ok 109 3 107 108 0x1312d00 (crd3 sc 1 0) wchk_107 wchk_108 (by decide) rfl
theorem wchk_110 : W.getD 110 [] = (legS (crd3 sc 1 0) 6).1 :=
  checkWSpecsZ_legStep all_wchks_ok 110 4 108 109 0x1312d00 (crd3 sc 1 0) wchk_108 wchk_109 (by decide) rfl
theorem wchk_111 : W.getD 111 [] = (legS (crd3 sc 1 0) 7).1 :=
  checkWSpecsZ_legStep all_wchks_ok 111 5 109 110 0x1312d00 (crd3 sc 1 0) wchk_109 wchk_110 (by decide) rfl
theorem wchk_112 : W.getD 112 [] = (legS (crd3 sc 1 0) 8).1 :=
  checkWSpecsZ_legStep all_wchks_ok 112 6 110 111 0x1312d00 (crd3 sc 1 0) wchk_110 wchk_111 (by decide) rfl
theorem wchk_113 : W.getD 113 [] = (legS (crd3 sc 1 0) 9).1 :=
  checkWSpecsZ_legStep all_wchks_ok 113 7 111 112 0x1312d00 (crd3 sc 1 0) wchk_111 wchk_112 (by decide) rfl
theorem wchk_114 : W.getD 114 [] = (legS (crd3 sc 1 0) 10).1 :=
  checkWSpecsZ_legStep all_wchks_ok 114 8 112 113 0x1312d00 (crd3 sc 1 0) wchk_112 wchk_113 (by decide) rfl
theorem wchk_115 : W.getD 115 [] = (legS (crd3 sc 1 0) 11).1 :=
  checkWSpecsZ_legStep all_wchks_ok 115 9 113 114 0x1312d00 (crd3 sc 1 0) wchk_113 wchk_114 (by decide) rfl
theorem wchk_116 : W.getD 116 [] = (legS (crd3 sc 2 2) 1).1 :=
  checkWSpecsZ_plain all_wchks_ok 116 _ (by decide) rfl
theorem wchk_117 : W.getD 117 [] = (legS (crd3 sc 2 2) 2).1 :=
  checkWSpecsZ_leg2 all_wchks_ok 117 116 0x1312d00 (crd3 sc 2 2) wchk_116 (by decide) rfl
theorem wchk_118 : W.getD 118 [] = (legS (crd3 sc 2 2) 3).1 :=
  checkWSpecsZ_legStep all_wchks_ok 118 1 116 117 0x1312d00 (crd3 sc 2 2) wchk_116 wchk_117 (by decide) rfl
theorem wchk_119 : W.getD 119 [] = (legS (crd3 sc 2 2) 4).1 :=
  checkWSpecsZ_legStep all_wchks_ok 119 2 117 118 0x1312d00 (crd3 sc 2 2) wchk_117 wchk_118 (by decide) rfl
theorem wchk_120 : W.getD 120 [] = (legS (crd3 sc 2 2) 5).1 :=
  checkWSpecsZ_legStep all_wchks_ok 120 3 118 119 0x1312d00 (crd3 sc 2 2) wchk_118 wchk_119 (by decide) rfl
theorem wchk_121 : W.getD 121 [] = (legS (crd3 sc 2 2) 6).1 :=
  checkWSpecsZ_legStep all_wchks_ok 121 4 119 120 0x1312d00 (crd3 sc 2 2) wchk_119 wchk_120 (by decide) rfl
theorem wchk_122 : W.getD 122 [] = (legS (crd3 sc 2 2) 7).1 :=
  checkWSpecsZ_legStep all_wchks_ok 122 5 120 121 0x1312d00 (crd3 sc 2 2) wchk_120 wchk_121 (by decide) rfl
theorem wchk_123 : W.getD 123 [] = (legS (crd3 sc 2 2) 8).1 :=
  checkWSpecsZ_legStep all_wchks_ok 123 6 121 122 0x1312d00 (crd3 sc 2 2) wchk_121 wchk_122 (by decide) rfl
theorem wchk_124 : W.getD 124 [] = (legS (crd3 sc 2 2) 9).1 :=
  checkWSpecsZ_legStep all_wchks_ok 124 7 122 123 0x1312d00 (crd3 sc 2 2) wchk_122 wchk_123 (by decide) rfl
theorem wchk_125 : W.getD 125 [] = (legS (crd3 sc 2 2) 10).1 :=
  checkWSpecsZ_legStep all_wchks_ok 125 8 123 124 0x1312d00 (crd3 sc 2 2) wchk_123 wchk_124 (by decide) rfl
theorem wchk_126 : W.getD 126 [] = (legS (crd3 sc 2 2) 11).1 :=
  checkWSpecsZ_legStep all_wchks_ok 126 9 124 125 0x1312d00 (crd3 sc 2 2) wchk_124 wchk_125 (by decide) rfl
theorem wchk_127 : W.getD 127 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 12)) :=
  checkWSpecsZ_mulTou all_wchks_ok 127 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 12) (by decide) rfl
theorem wchk_128 : W.getD 128 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 12)) :=
  checkWSpecsZ_mulTou all_wchks_ok 128 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 12) (by decide) rfl
theorem wchk_129 : W.getD 129 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 11)) :=
  checkWSpecsZ_mulTou all_wchks_ok 129 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 11) (by decide) rfl
theorem wchk_130 : W.getD 130 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 11)) :=
  checkWSpecsZ_mulTou all_wchks_ok 130 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 11) (by decide) rfl
theorem wchk_131 : W.getD 131 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 10)) :=
  checkWSpecsZ_mulTou all_wchks_ok 131 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 10) (by decide) rfl
theorem wchk_132 : W.getD 132 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 10)) :=
  checkWSpecsZ_mulTou all_wchks_ok 132 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 10) (by decide) rfl
theorem wchk_133 : W.getD 133 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 9)) :=
  checkWSpecsZ_mulTou all_wchks_ok 133 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 9) (by decide) rfl
theorem wchk_134 : W.getD 134 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 9)) :=
  checkWSpecsZ_mulTou all_wchks_ok 134 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 9) (by decide) rfl
theorem wchk_135 : W.getD 135 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 8)) :=
  checkWSpecsZ_mulTou all_wchks_ok 135 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 8) (by decide) rfl
theorem wchk_136 : W.getD 136 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 8)) :=
  checkWSpecsZ_mulTou all_wchks_ok 136 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 8) (by decide) rfl
theorem wchk_137 : W.getD 137 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).v), (-1, mul3 (uvt sc 0 0 2).u (uvt sc 0 0 2).t)]) (tou3 ch3 7)) :=
  checkWSpecsZ_mulTou all_wchks_ok 137 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 7) (by decide) rfl
theorem wchk_138 : W.getD 138 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).v), (-1, mul3 (uvt sc 0 1 3).u (uvt sc 0 1 3).t)]) (tou3 ch3 7)) :=
  checkWSpecsZ_mulTou all_wchks_ok 138 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 7) (by decide) rfl
theorem wchk_139 : W.getD 139 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 12)) :=
  checkWSpecsZ_mulTou all_wchks_ok 139 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 12) (by decide) rfl
theorem wchk_140 : W.getD 140 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 12)) :=
  checkWSpecsZ_mulTou all_wchks_ok 140 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 12) (by decide) rfl
theorem wchk_141 : W.getD 141 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 11)) :=
  checkWSpecsZ_mulTou all_wchks_ok 141 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 11) (by decide) rfl
theorem wchk_142 : W.getD 142 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 11)) :=
  checkWSpecsZ_mulTou all_wchks_ok 142 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 11) (by decide) rfl
theorem wchk_143 : W.getD 143 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 10)) :=
  checkWSpecsZ_mulTou all_wchks_ok 143 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 10) (by decide) rfl
theorem wchk_144 : W.getD 144 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 10)) :=
  checkWSpecsZ_mulTou all_wchks_ok 144 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 10) (by decide) rfl
theorem wchk_145 : W.getD 145 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 9)) :=
  checkWSpecsZ_mulTou all_wchks_ok 145 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 9) (by decide) rfl
theorem wchk_146 : W.getD 146 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 9)) :=
  checkWSpecsZ_mulTou all_wchks_ok 146 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 9) (by decide) rfl
theorem wchk_147 : W.getD 147 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 8)) :=
  checkWSpecsZ_mulTou all_wchks_ok 147 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 8) (by decide) rfl
theorem wchk_148 : W.getD 148 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 8)) :=
  checkWSpecsZ_mulTou all_wchks_ok 148 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 8) (by decide) rfl
theorem wchk_149 : W.getD 149 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (-1, mul3 (uvt sc 0 1 3).v (uvt sc 0 1 3).t)]) (tou3 ch3 7)) :=
  checkWSpecsZ_mulTou all_wchks_ok 149 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 7) (by decide) rfl
theorem wchk_150 : W.getD 150 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).v), (-1, mul3 (uvt sc 1 1 4).u (uvt sc 1 1 4).t)]) (tou3 ch3 7)) :=
  checkWSpecsZ_mulTou all_wchks_ok 150 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 7) (by decide) rfl
theorem wchk_151 : W.getD 151 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 0 2).u), (1, (uvt sc 0 0 2).v)]) (tou3 ch1 13)) :=
  checkWSpecsZ_mulSumTou all_wchks_ok 151 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) (tou3 ch1 13) (by decide) rfl
theorem wchk_152 : W.getD 152 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 0 1 3).u), (1, (uvt sc 0 1 3).v)]) (tou3 ch1 13)) :=
  checkWSpecsZ_mulSumTou all_wchks_ok 152 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) (tou3 ch1 13) (by decide) rfl
theorem wchk_153 : W.getD 153 [] = nrm3 (mul3 (lin3 [(1, (uvt sc 1 1 4).u), (1, (uvt sc 1 1 4).v)]) (tou3 ch1 13)) :=
  checkWSpecsZ_mulSumTou all_wchks_ok 153 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) (tou3 ch1 13) (by decide) rfl
theorem wchk_154 : W.getD 154 [] = nrm3 (dirPoly sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (1)) :=
  checkWSpecsZ_dirPoly all_wchks_ok 154 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (1) (by decide) rfl
theorem wchk_155 : W.getD 155 [] = nrm3 (dirPoly sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (1)) :=
  checkWSpecsZ_dirPoly all_wchks_ok 155 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (1) (by decide) rfl
theorem wchk_156 : W.getD 156 [] = nrm3 (dirPoly sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (1)) :=
  checkWSpecsZ_dirPoly all_wchks_ok 156 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (1) (by decide) rfl
theorem wchk_157 : W.getD 157 [] = nrm3 (dirPoly sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (-1)) :=
  checkWSpecsZ_dirPoly all_wchks_ok 157 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (-1) (by decide) rfl
theorem wchk_158 : W.getD 158 [] = nrm3 (dirPoly sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (-1)) :=
  checkWSpecsZ_dirPoly all_wchks_ok 158 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (-1) (by decide) rfl
theorem wchk_159 : W.getD 159 [] = nrm3 (dirPoly sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (-1)) :=
  checkWSpecsZ_dirPoly all_wchks_ok 159 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (-1) (by decide) rfl
theorem nn_ok0 : partsOK (supp3 sc nt) W ps_nn0 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 0 ps_nn0 (by decide) rfl
theorem nn_ok1 : partsOK (supp3 sc nt) W ps_nn1 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 1 ps_nn1 (by decide) rfl
theorem nn_ok2 : partsOK (supp3 sc nt) W ps_nn2 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 2 ps_nn2 (by decide) rfl
theorem nn_ok3 : partsOK (supp3 sc nt) W ps_nn3 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 3 ps_nn3 (by decide) rfl
theorem nn_ok4 : partsOK (supp3 sc nt) W ps_nn4 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 4 ps_nn4 (by decide) rfl
theorem nn_ok5 : partsOK (supp3 sc nt) W ps_nn5 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 5 ps_nn5 (by decide) rfl
theorem nn_ok6 : partsOK (supp3 sc nt) W ps_nn6 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 6 ps_nn6 (by decide) rfl
theorem nn_ok7 : partsOK (supp3 sc nt) W ps_nn7 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 7 ps_nn7 (by decide) rfl
theorem nn_ok8 : partsOK (supp3 sc nt) W ps_nn8 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 8 ps_nn8 (by decide) rfl
theorem nn_ok9 : partsOK (supp3 sc nt) W ps_nn9 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 9 ps_nn9 (by decide) rfl
theorem nn_ok10 : partsOK (supp3 sc nt) W ps_nn10 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 10 ps_nn10 (by decide) rfl
theorem nn_ok11 : partsOK (supp3 sc nt) W ps_nn11 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 11 ps_nn11 (by decide) rfl
theorem nn_ok12 : partsOK (supp3 sc nt) W ps_nn12 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 12 ps_nn12 (by decide) rfl
theorem nn_ok13 : partsOK (supp3 sc nt) W ps_nn13 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 13 ps_nn13 (by decide) rfl
theorem nn_ok14 : partsOK (supp3 sc nt) W ps_nn14 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 14 ps_nn14 (by decide) rfl
theorem nn_ok15 : partsOK (supp3 sc nt) W ps_nn15 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 15 ps_nn15 (by decide) rfl
theorem nn_ok16 : partsOK (supp3 sc nt) W ps_nn16 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 16 ps_nn16 (by decide) rfl
theorem nn_ok17 : partsOK (supp3 sc nt) W ps_nn17 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 17 ps_nn17 (by decide) rfl
theorem nn_ok18 : partsOK (supp3 sc nt) W ps_nn18 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 18 ps_nn18 (by decide) rfl
theorem nn_ok19 : partsOK (supp3 sc nt) W ps_nn19 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 19 ps_nn19 (by decide) rfl
theorem nn_ok20 : partsOK (supp3 sc nt) W ps_nn20 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 20 ps_nn20 (by decide) rfl
theorem nn_ok21 : partsOK (supp3 sc nt) W ps_nn21 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 21 ps_nn21 (by decide) rfl
theorem nn_ok22 : partsOK (supp3 sc nt) W ps_nn22 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 22 ps_nn22 (by decide) rfl
theorem nn_ok23 : partsOK (supp3 sc nt) W ps_nn23 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 23 ps_nn23 (by decide) rfl
theorem nn_ok24 : partsOK (supp3 sc nt) W ps_nn24 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 24 ps_nn24 (by decide) rfl
theorem nn_ok25 : partsOK (supp3 sc nt) W ps_nn25 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 25 ps_nn25 (by decide) rfl
theorem nn_ok26 : partsOK (supp3 sc nt) W ps_nn26 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 26 ps_nn26 (by decide) rfl
theorem nn_ok27 : partsOK (supp3 sc nt) W ps_nn27 = true :=
  allNNKeysOK_get (supp3 sc nt) W nnSpecs all_nn_ok 27 ps_nn27 (by decide) rfl

end Thomson.CapW0
