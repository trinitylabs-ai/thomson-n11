import PrismFour0_2
import PrismDuo1_2_0
import PrismDuo1_2_2
import PrismFour2_2
import PrismFour3_2
import PrismFour4_2
import PrismFour5_2
import PrismFour6_2
import PrismFour7_2
import PrismFour8_2
import PrismFour9_2
import PrismFour10_2
import PrismFour11_2
import PrismFour12_2
import PrismDuo13_2_0
import PrismDuo13_2_2
import PrismFour14_2
import PrismFour15_2
import PrismFour16_2
import PrismFour17_2
import PrismFour18_2
import PrismFour19_2
import PrismFour20_2
import PrismFour21_2
import PrismDuo22_2_0
import PrismDuo22_2_2
import PrismFour23_2
import PrismFour24_2
import PrismFour25_2
import PrismFour26_2
import PrismFour27_2
import PrismDuo28_2_0
import PrismDuo28_2_2
import PrismFour29_2
import PrismDuo30_2_0
import PrismDuo30_2_2
import PrismDuo31_2_0
import PrismDuo31_2_2
import PrismDuo32_2_0
import PrismDuo32_2_2
import PrismDuo33_2_0
import PrismDuo33_2_2
import PrismDuo34_2_0
import PrismDuo34_2_2
import PrismFour35_2
import PrismDuo36_2_0
import PrismDuo36_2_2
import PrismFour37_2
import PrismFour38_2
import PrismFour39_2
import PrismDuo40_2_0
import PrismDuo40_2_2
import PrismDuo41_2_0
import PrismDuo41_2_2
import PrismFour42_2
import PrismFour43_2
import PrismFour44_2
import PrismFour45_2
import PrismFour46_2
import PrismFour47_2
import PrismFour48_2
import PrismDuo49_2_0
import PrismDuo49_2_2
import PrismFour50_2
import PrismFour51_2
import PrismDuo52_2_0
import PrismDuo52_2_2
import PrismDuo53_2_0
import PrismDuo53_2_2
import PrismSolo54_2_0
import PrismSolo54_2_1
import PrismSolo54_2_2
import PrismSolo54_2_3
import PrismQuartet
import EarlyJetPrice74Data
import PrismLiteral
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9200000
set_option Elab.async false
def ls_p2_0_1 : List (Fin 55) := [0]
noncomputable def val_p2_0_1 := tot_0_2
theorem row_p2_0_1 : Same (cost all 2 ls_p2_0_1) (val_p2_0_1:Int) := paid_0_2
def ls_p2_1_2 : List (Fin 55) := [1]
noncomputable def val_p2_1_2 := residue2 du_1_2_0 du_1_2_2
theorem row_p2_1_2 : Same (cost all 2 ls_p2_1_2) (val_p2_1_2:Int) := link_two 2 1 du_1_2_0 du_1_2_2 duo_1_2_0 duo_1_2_2
def ls_p2_2_3 : List (Fin 55) := [2]
noncomputable def val_p2_2_3 := tot_2_2
theorem row_p2_2_3 : Same (cost all 2 ls_p2_2_3) (val_p2_2_3:Int) := paid_2_2
def ls_p2_1_3 : List (Fin 55) := ls_p2_1_2 ++ ls_p2_2_3
noncomputable def val_p2_1_3 := residue2 val_p2_1_2 val_p2_2_3
theorem row_p2_1_3 : Same (cost all 2 ls_p2_1_3) (val_p2_1_3:Int) := attach 2 ls_p2_1_2 ls_p2_2_3 val_p2_1_2 val_p2_2_3 row_p2_1_2 row_p2_2_3
def ls_p2_0_3 : List (Fin 55) := ls_p2_0_1 ++ ls_p2_1_3
noncomputable def val_p2_0_3 := residue2 val_p2_0_1 val_p2_1_3
theorem row_p2_0_3 : Same (cost all 2 ls_p2_0_3) (val_p2_0_3:Int) := attach 2 ls_p2_0_1 ls_p2_1_3 val_p2_0_1 val_p2_1_3 row_p2_0_1 row_p2_1_3
def ls_p2_3_4 : List (Fin 55) := [3]
noncomputable def val_p2_3_4 := tot_3_2
theorem row_p2_3_4 : Same (cost all 2 ls_p2_3_4) (val_p2_3_4:Int) := paid_3_2
def ls_p2_4_5 : List (Fin 55) := [4]
noncomputable def val_p2_4_5 := tot_4_2
theorem row_p2_4_5 : Same (cost all 2 ls_p2_4_5) (val_p2_4_5:Int) := paid_4_2
def ls_p2_5_6 : List (Fin 55) := [5]
noncomputable def val_p2_5_6 := tot_5_2
theorem row_p2_5_6 : Same (cost all 2 ls_p2_5_6) (val_p2_5_6:Int) := paid_5_2
def ls_p2_4_6 : List (Fin 55) := ls_p2_4_5 ++ ls_p2_5_6
noncomputable def val_p2_4_6 := residue2 val_p2_4_5 val_p2_5_6
theorem row_p2_4_6 : Same (cost all 2 ls_p2_4_6) (val_p2_4_6:Int) := attach 2 ls_p2_4_5 ls_p2_5_6 val_p2_4_5 val_p2_5_6 row_p2_4_5 row_p2_5_6
def ls_p2_3_6 : List (Fin 55) := ls_p2_3_4 ++ ls_p2_4_6
noncomputable def val_p2_3_6 := residue2 val_p2_3_4 val_p2_4_6
theorem row_p2_3_6 : Same (cost all 2 ls_p2_3_6) (val_p2_3_6:Int) := attach 2 ls_p2_3_4 ls_p2_4_6 val_p2_3_4 val_p2_4_6 row_p2_3_4 row_p2_4_6
def ls_p2_0_6 : List (Fin 55) := ls_p2_0_3 ++ ls_p2_3_6
noncomputable def val_p2_0_6 := residue2 val_p2_0_3 val_p2_3_6
theorem row_p2_0_6 : Same (cost all 2 ls_p2_0_6) (val_p2_0_6:Int) := attach 2 ls_p2_0_3 ls_p2_3_6 val_p2_0_3 val_p2_3_6 row_p2_0_3 row_p2_3_6
def ls_p2_6_7 : List (Fin 55) := [6]
noncomputable def val_p2_6_7 := tot_6_2
theorem row_p2_6_7 : Same (cost all 2 ls_p2_6_7) (val_p2_6_7:Int) := paid_6_2
def ls_p2_7_8 : List (Fin 55) := [7]
noncomputable def val_p2_7_8 := tot_7_2
theorem row_p2_7_8 : Same (cost all 2 ls_p2_7_8) (val_p2_7_8:Int) := paid_7_2
def ls_p2_8_9 : List (Fin 55) := [8]
noncomputable def val_p2_8_9 := tot_8_2
theorem row_p2_8_9 : Same (cost all 2 ls_p2_8_9) (val_p2_8_9:Int) := paid_8_2
def ls_p2_7_9 : List (Fin 55) := ls_p2_7_8 ++ ls_p2_8_9
noncomputable def val_p2_7_9 := residue2 val_p2_7_8 val_p2_8_9
theorem row_p2_7_9 : Same (cost all 2 ls_p2_7_9) (val_p2_7_9:Int) := attach 2 ls_p2_7_8 ls_p2_8_9 val_p2_7_8 val_p2_8_9 row_p2_7_8 row_p2_8_9
def ls_p2_6_9 : List (Fin 55) := ls_p2_6_7 ++ ls_p2_7_9
noncomputable def val_p2_6_9 := residue2 val_p2_6_7 val_p2_7_9
theorem row_p2_6_9 : Same (cost all 2 ls_p2_6_9) (val_p2_6_9:Int) := attach 2 ls_p2_6_7 ls_p2_7_9 val_p2_6_7 val_p2_7_9 row_p2_6_7 row_p2_7_9
def ls_p2_9_10 : List (Fin 55) := [9]
noncomputable def val_p2_9_10 := tot_9_2
theorem row_p2_9_10 : Same (cost all 2 ls_p2_9_10) (val_p2_9_10:Int) := paid_9_2
def ls_p2_10_11 : List (Fin 55) := [10]
noncomputable def val_p2_10_11 := tot_10_2
theorem row_p2_10_11 : Same (cost all 2 ls_p2_10_11) (val_p2_10_11:Int) := paid_10_2
def ls_p2_9_11 : List (Fin 55) := ls_p2_9_10 ++ ls_p2_10_11
noncomputable def val_p2_9_11 := residue2 val_p2_9_10 val_p2_10_11
theorem row_p2_9_11 : Same (cost all 2 ls_p2_9_11) (val_p2_9_11:Int) := attach 2 ls_p2_9_10 ls_p2_10_11 val_p2_9_10 val_p2_10_11 row_p2_9_10 row_p2_10_11
def ls_p2_11_12 : List (Fin 55) := [11]
noncomputable def val_p2_11_12 := tot_11_2
theorem row_p2_11_12 : Same (cost all 2 ls_p2_11_12) (val_p2_11_12:Int) := paid_11_2
def ls_p2_12_13 : List (Fin 55) := [12]
noncomputable def val_p2_12_13 := tot_12_2
theorem row_p2_12_13 : Same (cost all 2 ls_p2_12_13) (val_p2_12_13:Int) := paid_12_2
def ls_p2_11_13 : List (Fin 55) := ls_p2_11_12 ++ ls_p2_12_13
noncomputable def val_p2_11_13 := residue2 val_p2_11_12 val_p2_12_13
theorem row_p2_11_13 : Same (cost all 2 ls_p2_11_13) (val_p2_11_13:Int) := attach 2 ls_p2_11_12 ls_p2_12_13 val_p2_11_12 val_p2_12_13 row_p2_11_12 row_p2_12_13
def ls_p2_9_13 : List (Fin 55) := ls_p2_9_11 ++ ls_p2_11_13
noncomputable def val_p2_9_13 := residue2 val_p2_9_11 val_p2_11_13
theorem row_p2_9_13 : Same (cost all 2 ls_p2_9_13) (val_p2_9_13:Int) := attach 2 ls_p2_9_11 ls_p2_11_13 val_p2_9_11 val_p2_11_13 row_p2_9_11 row_p2_11_13
def ls_p2_6_13 : List (Fin 55) := ls_p2_6_9 ++ ls_p2_9_13
noncomputable def val_p2_6_13 := residue2 val_p2_6_9 val_p2_9_13
theorem row_p2_6_13 : Same (cost all 2 ls_p2_6_13) (val_p2_6_13:Int) := attach 2 ls_p2_6_9 ls_p2_9_13 val_p2_6_9 val_p2_9_13 row_p2_6_9 row_p2_9_13
def ls_p2_0_13 : List (Fin 55) := ls_p2_0_6 ++ ls_p2_6_13
noncomputable def val_p2_0_13 := residue2 val_p2_0_6 val_p2_6_13
theorem row_p2_0_13 : Same (cost all 2 ls_p2_0_13) (val_p2_0_13:Int) := attach 2 ls_p2_0_6 ls_p2_6_13 val_p2_0_6 val_p2_6_13 row_p2_0_6 row_p2_6_13
def ls_p2_13_14 : List (Fin 55) := [13]
noncomputable def val_p2_13_14 := residue2 du_13_2_0 du_13_2_2
theorem row_p2_13_14 : Same (cost all 2 ls_p2_13_14) (val_p2_13_14:Int) := link_two 2 13 du_13_2_0 du_13_2_2 duo_13_2_0 duo_13_2_2
def ls_p2_14_15 : List (Fin 55) := [14]
noncomputable def val_p2_14_15 := tot_14_2
theorem row_p2_14_15 : Same (cost all 2 ls_p2_14_15) (val_p2_14_15:Int) := paid_14_2
def ls_p2_15_16 : List (Fin 55) := [15]
noncomputable def val_p2_15_16 := tot_15_2
theorem row_p2_15_16 : Same (cost all 2 ls_p2_15_16) (val_p2_15_16:Int) := paid_15_2
def ls_p2_14_16 : List (Fin 55) := ls_p2_14_15 ++ ls_p2_15_16
noncomputable def val_p2_14_16 := residue2 val_p2_14_15 val_p2_15_16
theorem row_p2_14_16 : Same (cost all 2 ls_p2_14_16) (val_p2_14_16:Int) := attach 2 ls_p2_14_15 ls_p2_15_16 val_p2_14_15 val_p2_15_16 row_p2_14_15 row_p2_15_16
def ls_p2_13_16 : List (Fin 55) := ls_p2_13_14 ++ ls_p2_14_16
noncomputable def val_p2_13_16 := residue2 val_p2_13_14 val_p2_14_16
theorem row_p2_13_16 : Same (cost all 2 ls_p2_13_16) (val_p2_13_16:Int) := attach 2 ls_p2_13_14 ls_p2_14_16 val_p2_13_14 val_p2_14_16 row_p2_13_14 row_p2_14_16
def ls_p2_16_17 : List (Fin 55) := [16]
noncomputable def val_p2_16_17 := tot_16_2
theorem row_p2_16_17 : Same (cost all 2 ls_p2_16_17) (val_p2_16_17:Int) := paid_16_2
def ls_p2_17_18 : List (Fin 55) := [17]
noncomputable def val_p2_17_18 := tot_17_2
theorem row_p2_17_18 : Same (cost all 2 ls_p2_17_18) (val_p2_17_18:Int) := paid_17_2
def ls_p2_16_18 : List (Fin 55) := ls_p2_16_17 ++ ls_p2_17_18
noncomputable def val_p2_16_18 := residue2 val_p2_16_17 val_p2_17_18
theorem row_p2_16_18 : Same (cost all 2 ls_p2_16_18) (val_p2_16_18:Int) := attach 2 ls_p2_16_17 ls_p2_17_18 val_p2_16_17 val_p2_17_18 row_p2_16_17 row_p2_17_18
def ls_p2_18_19 : List (Fin 55) := [18]
noncomputable def val_p2_18_19 := tot_18_2
theorem row_p2_18_19 : Same (cost all 2 ls_p2_18_19) (val_p2_18_19:Int) := paid_18_2
def ls_p2_19_20 : List (Fin 55) := [19]
noncomputable def val_p2_19_20 := tot_19_2
theorem row_p2_19_20 : Same (cost all 2 ls_p2_19_20) (val_p2_19_20:Int) := paid_19_2
def ls_p2_18_20 : List (Fin 55) := ls_p2_18_19 ++ ls_p2_19_20
noncomputable def val_p2_18_20 := residue2 val_p2_18_19 val_p2_19_20
theorem row_p2_18_20 : Same (cost all 2 ls_p2_18_20) (val_p2_18_20:Int) := attach 2 ls_p2_18_19 ls_p2_19_20 val_p2_18_19 val_p2_19_20 row_p2_18_19 row_p2_19_20
def ls_p2_16_20 : List (Fin 55) := ls_p2_16_18 ++ ls_p2_18_20
noncomputable def val_p2_16_20 := residue2 val_p2_16_18 val_p2_18_20
theorem row_p2_16_20 : Same (cost all 2 ls_p2_16_20) (val_p2_16_20:Int) := attach 2 ls_p2_16_18 ls_p2_18_20 val_p2_16_18 val_p2_18_20 row_p2_16_18 row_p2_18_20
def ls_p2_13_20 : List (Fin 55) := ls_p2_13_16 ++ ls_p2_16_20
noncomputable def val_p2_13_20 := residue2 val_p2_13_16 val_p2_16_20
theorem row_p2_13_20 : Same (cost all 2 ls_p2_13_20) (val_p2_13_20:Int) := attach 2 ls_p2_13_16 ls_p2_16_20 val_p2_13_16 val_p2_16_20 row_p2_13_16 row_p2_16_20
def ls_p2_20_21 : List (Fin 55) := [20]
noncomputable def val_p2_20_21 := tot_20_2
theorem row_p2_20_21 : Same (cost all 2 ls_p2_20_21) (val_p2_20_21:Int) := paid_20_2
def ls_p2_21_22 : List (Fin 55) := [21]
noncomputable def val_p2_21_22 := tot_21_2
theorem row_p2_21_22 : Same (cost all 2 ls_p2_21_22) (val_p2_21_22:Int) := paid_21_2
def ls_p2_22_23 : List (Fin 55) := [22]
noncomputable def val_p2_22_23 := residue2 du_22_2_0 du_22_2_2
theorem row_p2_22_23 : Same (cost all 2 ls_p2_22_23) (val_p2_22_23:Int) := link_two 2 22 du_22_2_0 du_22_2_2 duo_22_2_0 duo_22_2_2
def ls_p2_21_23 : List (Fin 55) := ls_p2_21_22 ++ ls_p2_22_23
noncomputable def val_p2_21_23 := residue2 val_p2_21_22 val_p2_22_23
theorem row_p2_21_23 : Same (cost all 2 ls_p2_21_23) (val_p2_21_23:Int) := attach 2 ls_p2_21_22 ls_p2_22_23 val_p2_21_22 val_p2_22_23 row_p2_21_22 row_p2_22_23
def ls_p2_20_23 : List (Fin 55) := ls_p2_20_21 ++ ls_p2_21_23
noncomputable def val_p2_20_23 := residue2 val_p2_20_21 val_p2_21_23
theorem row_p2_20_23 : Same (cost all 2 ls_p2_20_23) (val_p2_20_23:Int) := attach 2 ls_p2_20_21 ls_p2_21_23 val_p2_20_21 val_p2_21_23 row_p2_20_21 row_p2_21_23
def ls_p2_23_24 : List (Fin 55) := [23]
noncomputable def val_p2_23_24 := tot_23_2
theorem row_p2_23_24 : Same (cost all 2 ls_p2_23_24) (val_p2_23_24:Int) := paid_23_2
def ls_p2_24_25 : List (Fin 55) := [24]
noncomputable def val_p2_24_25 := tot_24_2
theorem row_p2_24_25 : Same (cost all 2 ls_p2_24_25) (val_p2_24_25:Int) := paid_24_2
def ls_p2_23_25 : List (Fin 55) := ls_p2_23_24 ++ ls_p2_24_25
noncomputable def val_p2_23_25 := residue2 val_p2_23_24 val_p2_24_25
theorem row_p2_23_25 : Same (cost all 2 ls_p2_23_25) (val_p2_23_25:Int) := attach 2 ls_p2_23_24 ls_p2_24_25 val_p2_23_24 val_p2_24_25 row_p2_23_24 row_p2_24_25
def ls_p2_25_26 : List (Fin 55) := [25]
noncomputable def val_p2_25_26 := tot_25_2
theorem row_p2_25_26 : Same (cost all 2 ls_p2_25_26) (val_p2_25_26:Int) := paid_25_2
def ls_p2_26_27 : List (Fin 55) := [26]
noncomputable def val_p2_26_27 := tot_26_2
theorem row_p2_26_27 : Same (cost all 2 ls_p2_26_27) (val_p2_26_27:Int) := paid_26_2
def ls_p2_25_27 : List (Fin 55) := ls_p2_25_26 ++ ls_p2_26_27
noncomputable def val_p2_25_27 := residue2 val_p2_25_26 val_p2_26_27
theorem row_p2_25_27 : Same (cost all 2 ls_p2_25_27) (val_p2_25_27:Int) := attach 2 ls_p2_25_26 ls_p2_26_27 val_p2_25_26 val_p2_26_27 row_p2_25_26 row_p2_26_27
def ls_p2_23_27 : List (Fin 55) := ls_p2_23_25 ++ ls_p2_25_27
noncomputable def val_p2_23_27 := residue2 val_p2_23_25 val_p2_25_27
theorem row_p2_23_27 : Same (cost all 2 ls_p2_23_27) (val_p2_23_27:Int) := attach 2 ls_p2_23_25 ls_p2_25_27 val_p2_23_25 val_p2_25_27 row_p2_23_25 row_p2_25_27
def ls_p2_20_27 : List (Fin 55) := ls_p2_20_23 ++ ls_p2_23_27
noncomputable def val_p2_20_27 := residue2 val_p2_20_23 val_p2_23_27
theorem row_p2_20_27 : Same (cost all 2 ls_p2_20_27) (val_p2_20_27:Int) := attach 2 ls_p2_20_23 ls_p2_23_27 val_p2_20_23 val_p2_23_27 row_p2_20_23 row_p2_23_27
def ls_p2_13_27 : List (Fin 55) := ls_p2_13_20 ++ ls_p2_20_27
noncomputable def val_p2_13_27 := residue2 val_p2_13_20 val_p2_20_27
theorem row_p2_13_27 : Same (cost all 2 ls_p2_13_27) (val_p2_13_27:Int) := attach 2 ls_p2_13_20 ls_p2_20_27 val_p2_13_20 val_p2_20_27 row_p2_13_20 row_p2_20_27
def ls_p2_0_27 : List (Fin 55) := ls_p2_0_13 ++ ls_p2_13_27
noncomputable def val_p2_0_27 := residue2 val_p2_0_13 val_p2_13_27
theorem row_p2_0_27 : Same (cost all 2 ls_p2_0_27) (val_p2_0_27:Int) := attach 2 ls_p2_0_13 ls_p2_13_27 val_p2_0_13 val_p2_13_27 row_p2_0_13 row_p2_13_27
def ls_p2_27_28 : List (Fin 55) := [27]
noncomputable def val_p2_27_28 := tot_27_2
theorem row_p2_27_28 : Same (cost all 2 ls_p2_27_28) (val_p2_27_28:Int) := paid_27_2
def ls_p2_28_29 : List (Fin 55) := [28]
noncomputable def val_p2_28_29 := residue2 du_28_2_0 du_28_2_2
theorem row_p2_28_29 : Same (cost all 2 ls_p2_28_29) (val_p2_28_29:Int) := link_two 2 28 du_28_2_0 du_28_2_2 duo_28_2_0 duo_28_2_2
def ls_p2_29_30 : List (Fin 55) := [29]
noncomputable def val_p2_29_30 := tot_29_2
theorem row_p2_29_30 : Same (cost all 2 ls_p2_29_30) (val_p2_29_30:Int) := paid_29_2
def ls_p2_28_30 : List (Fin 55) := ls_p2_28_29 ++ ls_p2_29_30
noncomputable def val_p2_28_30 := residue2 val_p2_28_29 val_p2_29_30
theorem row_p2_28_30 : Same (cost all 2 ls_p2_28_30) (val_p2_28_30:Int) := attach 2 ls_p2_28_29 ls_p2_29_30 val_p2_28_29 val_p2_29_30 row_p2_28_29 row_p2_29_30
def ls_p2_27_30 : List (Fin 55) := ls_p2_27_28 ++ ls_p2_28_30
noncomputable def val_p2_27_30 := residue2 val_p2_27_28 val_p2_28_30
theorem row_p2_27_30 : Same (cost all 2 ls_p2_27_30) (val_p2_27_30:Int) := attach 2 ls_p2_27_28 ls_p2_28_30 val_p2_27_28 val_p2_28_30 row_p2_27_28 row_p2_28_30
def ls_p2_30_31 : List (Fin 55) := [30]
noncomputable def val_p2_30_31 := residue2 du_30_2_0 du_30_2_2
theorem row_p2_30_31 : Same (cost all 2 ls_p2_30_31) (val_p2_30_31:Int) := link_two 2 30 du_30_2_0 du_30_2_2 duo_30_2_0 duo_30_2_2
def ls_p2_31_32 : List (Fin 55) := [31]
noncomputable def val_p2_31_32 := residue2 du_31_2_0 du_31_2_2
theorem row_p2_31_32 : Same (cost all 2 ls_p2_31_32) (val_p2_31_32:Int) := link_two 2 31 du_31_2_0 du_31_2_2 duo_31_2_0 duo_31_2_2
def ls_p2_30_32 : List (Fin 55) := ls_p2_30_31 ++ ls_p2_31_32
noncomputable def val_p2_30_32 := residue2 val_p2_30_31 val_p2_31_32
theorem row_p2_30_32 : Same (cost all 2 ls_p2_30_32) (val_p2_30_32:Int) := attach 2 ls_p2_30_31 ls_p2_31_32 val_p2_30_31 val_p2_31_32 row_p2_30_31 row_p2_31_32
def ls_p2_32_33 : List (Fin 55) := [32]
noncomputable def val_p2_32_33 := residue2 du_32_2_0 du_32_2_2
theorem row_p2_32_33 : Same (cost all 2 ls_p2_32_33) (val_p2_32_33:Int) := link_two 2 32 du_32_2_0 du_32_2_2 duo_32_2_0 duo_32_2_2
def ls_p2_33_34 : List (Fin 55) := [33]
noncomputable def val_p2_33_34 := residue2 du_33_2_0 du_33_2_2
theorem row_p2_33_34 : Same (cost all 2 ls_p2_33_34) (val_p2_33_34:Int) := link_two 2 33 du_33_2_0 du_33_2_2 duo_33_2_0 duo_33_2_2
def ls_p2_32_34 : List (Fin 55) := ls_p2_32_33 ++ ls_p2_33_34
noncomputable def val_p2_32_34 := residue2 val_p2_32_33 val_p2_33_34
theorem row_p2_32_34 : Same (cost all 2 ls_p2_32_34) (val_p2_32_34:Int) := attach 2 ls_p2_32_33 ls_p2_33_34 val_p2_32_33 val_p2_33_34 row_p2_32_33 row_p2_33_34
def ls_p2_30_34 : List (Fin 55) := ls_p2_30_32 ++ ls_p2_32_34
noncomputable def val_p2_30_34 := residue2 val_p2_30_32 val_p2_32_34
theorem row_p2_30_34 : Same (cost all 2 ls_p2_30_34) (val_p2_30_34:Int) := attach 2 ls_p2_30_32 ls_p2_32_34 val_p2_30_32 val_p2_32_34 row_p2_30_32 row_p2_32_34
def ls_p2_27_34 : List (Fin 55) := ls_p2_27_30 ++ ls_p2_30_34
noncomputable def val_p2_27_34 := residue2 val_p2_27_30 val_p2_30_34
theorem row_p2_27_34 : Same (cost all 2 ls_p2_27_34) (val_p2_27_34:Int) := attach 2 ls_p2_27_30 ls_p2_30_34 val_p2_27_30 val_p2_30_34 row_p2_27_30 row_p2_30_34
def ls_p2_34_35 : List (Fin 55) := [34]
noncomputable def val_p2_34_35 := residue2 du_34_2_0 du_34_2_2
theorem row_p2_34_35 : Same (cost all 2 ls_p2_34_35) (val_p2_34_35:Int) := link_two 2 34 du_34_2_0 du_34_2_2 duo_34_2_0 duo_34_2_2
def ls_p2_35_36 : List (Fin 55) := [35]
noncomputable def val_p2_35_36 := tot_35_2
theorem row_p2_35_36 : Same (cost all 2 ls_p2_35_36) (val_p2_35_36:Int) := paid_35_2
def ls_p2_36_37 : List (Fin 55) := [36]
noncomputable def val_p2_36_37 := residue2 du_36_2_0 du_36_2_2
theorem row_p2_36_37 : Same (cost all 2 ls_p2_36_37) (val_p2_36_37:Int) := link_two 2 36 du_36_2_0 du_36_2_2 duo_36_2_0 duo_36_2_2
def ls_p2_35_37 : List (Fin 55) := ls_p2_35_36 ++ ls_p2_36_37
noncomputable def val_p2_35_37 := residue2 val_p2_35_36 val_p2_36_37
theorem row_p2_35_37 : Same (cost all 2 ls_p2_35_37) (val_p2_35_37:Int) := attach 2 ls_p2_35_36 ls_p2_36_37 val_p2_35_36 val_p2_36_37 row_p2_35_36 row_p2_36_37
def ls_p2_34_37 : List (Fin 55) := ls_p2_34_35 ++ ls_p2_35_37
noncomputable def val_p2_34_37 := residue2 val_p2_34_35 val_p2_35_37
theorem row_p2_34_37 : Same (cost all 2 ls_p2_34_37) (val_p2_34_37:Int) := attach 2 ls_p2_34_35 ls_p2_35_37 val_p2_34_35 val_p2_35_37 row_p2_34_35 row_p2_35_37
def ls_p2_37_38 : List (Fin 55) := [37]
noncomputable def val_p2_37_38 := tot_37_2
theorem row_p2_37_38 : Same (cost all 2 ls_p2_37_38) (val_p2_37_38:Int) := paid_37_2
def ls_p2_38_39 : List (Fin 55) := [38]
noncomputable def val_p2_38_39 := tot_38_2
theorem row_p2_38_39 : Same (cost all 2 ls_p2_38_39) (val_p2_38_39:Int) := paid_38_2
def ls_p2_37_39 : List (Fin 55) := ls_p2_37_38 ++ ls_p2_38_39
noncomputable def val_p2_37_39 := residue2 val_p2_37_38 val_p2_38_39
theorem row_p2_37_39 : Same (cost all 2 ls_p2_37_39) (val_p2_37_39:Int) := attach 2 ls_p2_37_38 ls_p2_38_39 val_p2_37_38 val_p2_38_39 row_p2_37_38 row_p2_38_39
def ls_p2_39_40 : List (Fin 55) := [39]
noncomputable def val_p2_39_40 := tot_39_2
theorem row_p2_39_40 : Same (cost all 2 ls_p2_39_40) (val_p2_39_40:Int) := paid_39_2
def ls_p2_40_41 : List (Fin 55) := [40]
noncomputable def val_p2_40_41 := residue2 du_40_2_0 du_40_2_2
theorem row_p2_40_41 : Same (cost all 2 ls_p2_40_41) (val_p2_40_41:Int) := link_two 2 40 du_40_2_0 du_40_2_2 duo_40_2_0 duo_40_2_2
def ls_p2_39_41 : List (Fin 55) := ls_p2_39_40 ++ ls_p2_40_41
noncomputable def val_p2_39_41 := residue2 val_p2_39_40 val_p2_40_41
theorem row_p2_39_41 : Same (cost all 2 ls_p2_39_41) (val_p2_39_41:Int) := attach 2 ls_p2_39_40 ls_p2_40_41 val_p2_39_40 val_p2_40_41 row_p2_39_40 row_p2_40_41
def ls_p2_37_41 : List (Fin 55) := ls_p2_37_39 ++ ls_p2_39_41
noncomputable def val_p2_37_41 := residue2 val_p2_37_39 val_p2_39_41
theorem row_p2_37_41 : Same (cost all 2 ls_p2_37_41) (val_p2_37_41:Int) := attach 2 ls_p2_37_39 ls_p2_39_41 val_p2_37_39 val_p2_39_41 row_p2_37_39 row_p2_39_41
def ls_p2_34_41 : List (Fin 55) := ls_p2_34_37 ++ ls_p2_37_41
noncomputable def val_p2_34_41 := residue2 val_p2_34_37 val_p2_37_41
theorem row_p2_34_41 : Same (cost all 2 ls_p2_34_41) (val_p2_34_41:Int) := attach 2 ls_p2_34_37 ls_p2_37_41 val_p2_34_37 val_p2_37_41 row_p2_34_37 row_p2_37_41
def ls_p2_27_41 : List (Fin 55) := ls_p2_27_34 ++ ls_p2_34_41
noncomputable def val_p2_27_41 := residue2 val_p2_27_34 val_p2_34_41
theorem row_p2_27_41 : Same (cost all 2 ls_p2_27_41) (val_p2_27_41:Int) := attach 2 ls_p2_27_34 ls_p2_34_41 val_p2_27_34 val_p2_34_41 row_p2_27_34 row_p2_34_41
def ls_p2_41_42 : List (Fin 55) := [41]
noncomputable def val_p2_41_42 := residue2 du_41_2_0 du_41_2_2
theorem row_p2_41_42 : Same (cost all 2 ls_p2_41_42) (val_p2_41_42:Int) := link_two 2 41 du_41_2_0 du_41_2_2 duo_41_2_0 duo_41_2_2
def ls_p2_42_43 : List (Fin 55) := [42]
noncomputable def val_p2_42_43 := tot_42_2
theorem row_p2_42_43 : Same (cost all 2 ls_p2_42_43) (val_p2_42_43:Int) := paid_42_2
def ls_p2_43_44 : List (Fin 55) := [43]
noncomputable def val_p2_43_44 := tot_43_2
theorem row_p2_43_44 : Same (cost all 2 ls_p2_43_44) (val_p2_43_44:Int) := paid_43_2
def ls_p2_42_44 : List (Fin 55) := ls_p2_42_43 ++ ls_p2_43_44
noncomputable def val_p2_42_44 := residue2 val_p2_42_43 val_p2_43_44
theorem row_p2_42_44 : Same (cost all 2 ls_p2_42_44) (val_p2_42_44:Int) := attach 2 ls_p2_42_43 ls_p2_43_44 val_p2_42_43 val_p2_43_44 row_p2_42_43 row_p2_43_44
def ls_p2_41_44 : List (Fin 55) := ls_p2_41_42 ++ ls_p2_42_44
noncomputable def val_p2_41_44 := residue2 val_p2_41_42 val_p2_42_44
theorem row_p2_41_44 : Same (cost all 2 ls_p2_41_44) (val_p2_41_44:Int) := attach 2 ls_p2_41_42 ls_p2_42_44 val_p2_41_42 val_p2_42_44 row_p2_41_42 row_p2_42_44
def ls_p2_44_45 : List (Fin 55) := [44]
noncomputable def val_p2_44_45 := tot_44_2
theorem row_p2_44_45 : Same (cost all 2 ls_p2_44_45) (val_p2_44_45:Int) := paid_44_2
def ls_p2_45_46 : List (Fin 55) := [45]
noncomputable def val_p2_45_46 := tot_45_2
theorem row_p2_45_46 : Same (cost all 2 ls_p2_45_46) (val_p2_45_46:Int) := paid_45_2
def ls_p2_44_46 : List (Fin 55) := ls_p2_44_45 ++ ls_p2_45_46
noncomputable def val_p2_44_46 := residue2 val_p2_44_45 val_p2_45_46
theorem row_p2_44_46 : Same (cost all 2 ls_p2_44_46) (val_p2_44_46:Int) := attach 2 ls_p2_44_45 ls_p2_45_46 val_p2_44_45 val_p2_45_46 row_p2_44_45 row_p2_45_46
def ls_p2_46_47 : List (Fin 55) := [46]
noncomputable def val_p2_46_47 := tot_46_2
theorem row_p2_46_47 : Same (cost all 2 ls_p2_46_47) (val_p2_46_47:Int) := paid_46_2
def ls_p2_47_48 : List (Fin 55) := [47]
noncomputable def val_p2_47_48 := tot_47_2
theorem row_p2_47_48 : Same (cost all 2 ls_p2_47_48) (val_p2_47_48:Int) := paid_47_2
def ls_p2_46_48 : List (Fin 55) := ls_p2_46_47 ++ ls_p2_47_48
noncomputable def val_p2_46_48 := residue2 val_p2_46_47 val_p2_47_48
theorem row_p2_46_48 : Same (cost all 2 ls_p2_46_48) (val_p2_46_48:Int) := attach 2 ls_p2_46_47 ls_p2_47_48 val_p2_46_47 val_p2_47_48 row_p2_46_47 row_p2_47_48
def ls_p2_44_48 : List (Fin 55) := ls_p2_44_46 ++ ls_p2_46_48
noncomputable def val_p2_44_48 := residue2 val_p2_44_46 val_p2_46_48
theorem row_p2_44_48 : Same (cost all 2 ls_p2_44_48) (val_p2_44_48:Int) := attach 2 ls_p2_44_46 ls_p2_46_48 val_p2_44_46 val_p2_46_48 row_p2_44_46 row_p2_46_48
def ls_p2_41_48 : List (Fin 55) := ls_p2_41_44 ++ ls_p2_44_48
noncomputable def val_p2_41_48 := residue2 val_p2_41_44 val_p2_44_48
theorem row_p2_41_48 : Same (cost all 2 ls_p2_41_48) (val_p2_41_48:Int) := attach 2 ls_p2_41_44 ls_p2_44_48 val_p2_41_44 val_p2_44_48 row_p2_41_44 row_p2_44_48
def ls_p2_48_49 : List (Fin 55) := [48]
noncomputable def val_p2_48_49 := tot_48_2
theorem row_p2_48_49 : Same (cost all 2 ls_p2_48_49) (val_p2_48_49:Int) := paid_48_2
def ls_p2_49_50 : List (Fin 55) := [49]
noncomputable def val_p2_49_50 := residue2 du_49_2_0 du_49_2_2
theorem row_p2_49_50 : Same (cost all 2 ls_p2_49_50) (val_p2_49_50:Int) := link_two 2 49 du_49_2_0 du_49_2_2 duo_49_2_0 duo_49_2_2
def ls_p2_50_51 : List (Fin 55) := [50]
noncomputable def val_p2_50_51 := tot_50_2
theorem row_p2_50_51 : Same (cost all 2 ls_p2_50_51) (val_p2_50_51:Int) := paid_50_2
def ls_p2_49_51 : List (Fin 55) := ls_p2_49_50 ++ ls_p2_50_51
noncomputable def val_p2_49_51 := residue2 val_p2_49_50 val_p2_50_51
theorem row_p2_49_51 : Same (cost all 2 ls_p2_49_51) (val_p2_49_51:Int) := attach 2 ls_p2_49_50 ls_p2_50_51 val_p2_49_50 val_p2_50_51 row_p2_49_50 row_p2_50_51
def ls_p2_48_51 : List (Fin 55) := ls_p2_48_49 ++ ls_p2_49_51
noncomputable def val_p2_48_51 := residue2 val_p2_48_49 val_p2_49_51
theorem row_p2_48_51 : Same (cost all 2 ls_p2_48_51) (val_p2_48_51:Int) := attach 2 ls_p2_48_49 ls_p2_49_51 val_p2_48_49 val_p2_49_51 row_p2_48_49 row_p2_49_51
def ls_p2_51_52 : List (Fin 55) := [51]
noncomputable def val_p2_51_52 := tot_51_2
theorem row_p2_51_52 : Same (cost all 2 ls_p2_51_52) (val_p2_51_52:Int) := paid_51_2
def ls_p2_52_53 : List (Fin 55) := [52]
noncomputable def val_p2_52_53 := residue2 du_52_2_0 du_52_2_2
theorem row_p2_52_53 : Same (cost all 2 ls_p2_52_53) (val_p2_52_53:Int) := link_two 2 52 du_52_2_0 du_52_2_2 duo_52_2_0 duo_52_2_2
def ls_p2_51_53 : List (Fin 55) := ls_p2_51_52 ++ ls_p2_52_53
noncomputable def val_p2_51_53 := residue2 val_p2_51_52 val_p2_52_53
theorem row_p2_51_53 : Same (cost all 2 ls_p2_51_53) (val_p2_51_53:Int) := attach 2 ls_p2_51_52 ls_p2_52_53 val_p2_51_52 val_p2_52_53 row_p2_51_52 row_p2_52_53
def ls_p2_53_54 : List (Fin 55) := [53]
noncomputable def val_p2_53_54 := residue2 du_53_2_0 du_53_2_2
theorem row_p2_53_54 : Same (cost all 2 ls_p2_53_54) (val_p2_53_54:Int) := link_two 2 53 du_53_2_0 du_53_2_2 duo_53_2_0 duo_53_2_2
def ls_p2_54_55 : List (Fin 55) := [54]
noncomputable def val_p2_54_55 := residue4 u_54_2_0 u_54_2_1 u_54_2_2 u_54_2_3
theorem row_p2_54_55 : Same (cost all 2 ls_p2_54_55) (val_p2_54_55:Int) := signedPoint 2 54 u_54_2_0 u_54_2_1 u_54_2_2 u_54_2_3 row_54_2_0 row_54_2_1 row_54_2_2 row_54_2_3
def ls_p2_53_55 : List (Fin 55) := ls_p2_53_54 ++ ls_p2_54_55
noncomputable def val_p2_53_55 := residue2 val_p2_53_54 val_p2_54_55
theorem row_p2_53_55 : Same (cost all 2 ls_p2_53_55) (val_p2_53_55:Int) := attach 2 ls_p2_53_54 ls_p2_54_55 val_p2_53_54 val_p2_54_55 row_p2_53_54 row_p2_54_55
def ls_p2_51_55 : List (Fin 55) := ls_p2_51_53 ++ ls_p2_53_55
noncomputable def val_p2_51_55 := residue2 val_p2_51_53 val_p2_53_55
theorem row_p2_51_55 : Same (cost all 2 ls_p2_51_55) (val_p2_51_55:Int) := attach 2 ls_p2_51_53 ls_p2_53_55 val_p2_51_53 val_p2_53_55 row_p2_51_53 row_p2_53_55
def ls_p2_48_55 : List (Fin 55) := ls_p2_48_51 ++ ls_p2_51_55
noncomputable def val_p2_48_55 := residue2 val_p2_48_51 val_p2_51_55
theorem row_p2_48_55 : Same (cost all 2 ls_p2_48_55) (val_p2_48_55:Int) := attach 2 ls_p2_48_51 ls_p2_51_55 val_p2_48_51 val_p2_51_55 row_p2_48_51 row_p2_51_55
def ls_p2_41_55 : List (Fin 55) := ls_p2_41_48 ++ ls_p2_48_55
noncomputable def val_p2_41_55 := residue2 val_p2_41_48 val_p2_48_55
theorem row_p2_41_55 : Same (cost all 2 ls_p2_41_55) (val_p2_41_55:Int) := attach 2 ls_p2_41_48 ls_p2_48_55 val_p2_41_48 val_p2_48_55 row_p2_41_48 row_p2_48_55
def ls_p2_27_55 : List (Fin 55) := ls_p2_27_41 ++ ls_p2_41_55
noncomputable def val_p2_27_55 := residue2 val_p2_27_41 val_p2_41_55
theorem row_p2_27_55 : Same (cost all 2 ls_p2_27_55) (val_p2_27_55:Int) := attach 2 ls_p2_27_41 ls_p2_41_55 val_p2_27_41 val_p2_41_55 row_p2_27_41 row_p2_41_55
def ls_p2_0_55 : List (Fin 55) := ls_p2_0_27 ++ ls_p2_27_55
noncomputable def val_p2_0_55 := residue2 val_p2_0_27 val_p2_27_55
theorem row_p2_0_55 : Same (cost all 2 ls_p2_0_55) (val_p2_0_55:Int) := attach 2 ls_p2_0_27 ls_p2_27_55 val_p2_0_27 val_p2_27_55 row_p2_0_27 row_p2_27_55
def balance2 : Nat := prismNat% 95000000002
theorem invoice2 : Same (cost all 2 (List.finRange 55)) (balance2:Int) :=
  receipt55 2 ls_p2_0_55 val_p2_0_55 balance2 row_p2_0_55 (by decide +kernel) (by decide +kernel)
#print axioms invoice2
end
end Thomson.Prism.Route.Fold.U
