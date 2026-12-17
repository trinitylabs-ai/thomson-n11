import SidePhysical73
import SideSpin42
import SideUnion73_0_209
import SideUnion73B_0_209
import PrismLayoutTest0
import PrismLayoutTest1
import PrismLayoutTest2
import PrismLayoutTest3
import PrismLayoutTest4
import PrismLayoutTest5
import PrismLayoutTest6
import PrismLayoutTest7
import SideFee73P0
import SideFee73P1
import SideFee73P2
namespace Thomson.Prism.Route.Cash73
open Fold.U Spin42 Spin42.After73
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 32000
private theorem asCollection {i : I} {ps : List Panel} {t : Int}
    (h : value i ps t) (he : ps = collection) : value i collection t := by rw [← he]; exact h
private theorem together {α : Type} {x y xx yy : List α} (a : x=xx) (b : y=yy) : x++y = xx++yy :=
  congrArg₂ (fun p q : List α => p++q) a b
private theorem lengths {α : Type} {x y : List α} {a b : Nat} (u : x.length = a) (v : y.length = b) : (x++y).length = a+b :=
  List.length_append.trans (congrArg₂ Nat.add u v)
private theorem same0_0_0_24 : B0.Side73.cols_0_0_24.length = 24 := rfl
private theorem same0_0_24_49 : B0.Side73.cols_0_24_49.length = 25 := rfl
private theorem same0_0_0_49 : B0.Side73.cols_0_0_49.length = 49 := lengths same0_0_0_24 same0_0_24_49
private theorem same0_0_49_73 : B0.Side73.cols_0_49_73.length = 24 := rfl
private theorem same0_0_73_98 : B0.Side73.cols_0_73_98.length = 25 := rfl
private theorem same0_0_49_98 : B0.Side73.cols_0_49_98.length = 49 := lengths same0_0_49_73 same0_0_73_98
private theorem same0_0_0_98 : B0.Side73.cols_0_0_98.length = 98 := lengths same0_0_0_49 same0_0_49_98
private theorem same0_0_98_122 : B0.Side73.cols_0_98_122.length = 24 := rfl
private theorem same0_0_122_147 : B0.Side73.cols_0_122_147.length = 25 := rfl
private theorem same0_0_98_147 : B0.Side73.cols_0_98_147.length = 49 := lengths same0_0_98_122 same0_0_122_147
private theorem same0_0_147_172 : B0.Side73.cols_0_147_172.length = 25 := rfl
private theorem same0_0_172_197 : B0.Side73.cols_0_172_197.length = 25 := rfl
private theorem same0_0_147_197 : B0.Side73.cols_0_147_197.length = 50 := lengths same0_0_147_172 same0_0_172_197
private theorem same0_0_98_197 : B0.Side73.cols_0_98_197.length = 99 := lengths same0_0_98_147 same0_0_147_197
private theorem same0_0_0_197 : B0.Side73.cols_0_0_197.length = 197 := lengths same0_0_0_98 same0_0_98_197
private theorem same0_0_197_221 : B0.Side73.cols_0_197_221.length = 24 := rfl
private theorem same0_0_221_246 : B0.Side73.cols_0_221_246.length = 25 := rfl
private theorem same0_0_197_246 : B0.Side73.cols_0_197_246.length = 49 := lengths same0_0_197_221 same0_0_221_246
private theorem same0_0_246_271 : B0.Side73.cols_0_246_271.length = 25 := rfl
private theorem same0_0_271_296 : B0.Side73.cols_0_271_296.length = 25 := rfl
private theorem same0_0_246_296 : B0.Side73.cols_0_246_296.length = 50 := lengths same0_0_246_271 same0_0_271_296
private theorem same0_0_197_296 : B0.Side73.cols_0_197_296.length = 99 := lengths same0_0_197_246 same0_0_246_296
private theorem same0_0_296_320 : B0.Side73.cols_0_296_320.length = 24 := rfl
private theorem same0_0_320_345 : B0.Side73.cols_0_320_345.length = 25 := rfl
private theorem same0_0_296_345 : B0.Side73.cols_0_296_345.length = 49 := lengths same0_0_296_320 same0_0_320_345
private theorem same0_0_345_370 : B0.Side73.cols_0_345_370.length = 25 := rfl
private theorem same0_0_370_395 : B0.Side73.cols_0_370_395.length = 25 := rfl
private theorem same0_0_345_395 : B0.Side73.cols_0_345_395.length = 50 := lengths same0_0_345_370 same0_0_370_395
private theorem same0_0_296_395 : B0.Side73.cols_0_296_395.length = 99 := lengths same0_0_296_345 same0_0_345_395
private theorem same0_0_197_395 : B0.Side73.cols_0_197_395.length = 198 := lengths same0_0_197_296 same0_0_296_395
private theorem same0_0_0_395 : B0.Side73.cols_0_0_395.length = 395 := lengths same0_0_0_197 same0_0_197_395
private theorem size0 : (B0.Side73.cols_0_0_395.map (bar B0.base)).length = 395 := by rw [List.length_map]; exact same0_0_0_395
private theorem same1_0_0_24 : B1.Side73.cols_0_0_24.length = 24 := rfl
private theorem same1_0_24_48 : B1.Side73.cols_0_24_48.length = 24 := rfl
private theorem same1_0_0_48 : B1.Side73.cols_0_0_48.length = 48 := lengths same1_0_0_24 same1_0_24_48
private theorem same1_0_48_72 : B1.Side73.cols_0_48_72.length = 24 := rfl
private theorem same1_0_72_96 : B1.Side73.cols_0_72_96.length = 24 := rfl
private theorem same1_0_48_96 : B1.Side73.cols_0_48_96.length = 48 := lengths same1_0_48_72 same1_0_72_96
private theorem same1_0_0_96 : B1.Side73.cols_0_0_96.length = 96 := lengths same1_0_0_48 same1_0_48_96
private theorem same1_0_96_120 : B1.Side73.cols_0_96_120.length = 24 := rfl
private theorem same1_0_120_144 : B1.Side73.cols_0_120_144.length = 24 := rfl
private theorem same1_0_96_144 : B1.Side73.cols_0_96_144.length = 48 := lengths same1_0_96_120 same1_0_120_144
private theorem same1_0_144_168 : B1.Side73.cols_0_144_168.length = 24 := rfl
private theorem same1_0_168_192 : B1.Side73.cols_0_168_192.length = 24 := rfl
private theorem same1_0_144_192 : B1.Side73.cols_0_144_192.length = 48 := lengths same1_0_144_168 same1_0_168_192
private theorem same1_0_96_192 : B1.Side73.cols_0_96_192.length = 96 := lengths same1_0_96_144 same1_0_144_192
private theorem same1_0_0_192 : B1.Side73.cols_0_0_192.length = 192 := lengths same1_0_0_96 same1_0_96_192
private theorem same1_0_192_216 : B1.Side73.cols_0_192_216.length = 24 := rfl
private theorem same1_0_216_240 : B1.Side73.cols_0_216_240.length = 24 := rfl
private theorem same1_0_192_240 : B1.Side73.cols_0_192_240.length = 48 := lengths same1_0_192_216 same1_0_216_240
private theorem same1_0_240_264 : B1.Side73.cols_0_240_264.length = 24 := rfl
private theorem same1_0_264_288 : B1.Side73.cols_0_264_288.length = 24 := rfl
private theorem same1_0_240_288 : B1.Side73.cols_0_240_288.length = 48 := lengths same1_0_240_264 same1_0_264_288
private theorem same1_0_192_288 : B1.Side73.cols_0_192_288.length = 96 := lengths same1_0_192_240 same1_0_240_288
private theorem same1_0_288_312 : B1.Side73.cols_0_288_312.length = 24 := rfl
private theorem same1_0_312_336 : B1.Side73.cols_0_312_336.length = 24 := rfl
private theorem same1_0_288_336 : B1.Side73.cols_0_288_336.length = 48 := lengths same1_0_288_312 same1_0_312_336
private theorem same1_0_336_360 : B1.Side73.cols_0_336_360.length = 24 := rfl
private theorem same1_0_360_385 : B1.Side73.cols_0_360_385.length = 25 := rfl
private theorem same1_0_336_385 : B1.Side73.cols_0_336_385.length = 49 := lengths same1_0_336_360 same1_0_360_385
private theorem same1_0_288_385 : B1.Side73.cols_0_288_385.length = 97 := lengths same1_0_288_336 same1_0_336_385
private theorem same1_0_192_385 : B1.Side73.cols_0_192_385.length = 193 := lengths same1_0_192_288 same1_0_288_385
private theorem same1_0_0_385 : B1.Side73.cols_0_0_385.length = 385 := lengths same1_0_0_192 same1_0_192_385
private theorem size1 : (B1.Side73.cols_0_0_385.map (bar B1.base)).length = 385 := by rw [List.length_map]; exact same1_0_0_385
private theorem same2_0_0_24 : B2.Side73.cols_0_0_24.length = 24 := rfl
private theorem same2_0_24_48 : B2.Side73.cols_0_24_48.length = 24 := rfl
private theorem same2_0_0_48 : B2.Side73.cols_0_0_48.length = 48 := lengths same2_0_0_24 same2_0_24_48
private theorem same2_0_48_72 : B2.Side73.cols_0_48_72.length = 24 := rfl
private theorem same2_0_72_96 : B2.Side73.cols_0_72_96.length = 24 := rfl
private theorem same2_0_48_96 : B2.Side73.cols_0_48_96.length = 48 := lengths same2_0_48_72 same2_0_72_96
private theorem same2_0_0_96 : B2.Side73.cols_0_0_96.length = 96 := lengths same2_0_0_48 same2_0_48_96
private theorem same2_0_96_120 : B2.Side73.cols_0_96_120.length = 24 := rfl
private theorem same2_0_120_144 : B2.Side73.cols_0_120_144.length = 24 := rfl
private theorem same2_0_96_144 : B2.Side73.cols_0_96_144.length = 48 := lengths same2_0_96_120 same2_0_120_144
private theorem same2_0_144_168 : B2.Side73.cols_0_144_168.length = 24 := rfl
private theorem same2_0_168_192 : B2.Side73.cols_0_168_192.length = 24 := rfl
private theorem same2_0_144_192 : B2.Side73.cols_0_144_192.length = 48 := lengths same2_0_144_168 same2_0_168_192
private theorem same2_0_96_192 : B2.Side73.cols_0_96_192.length = 96 := lengths same2_0_96_144 same2_0_144_192
private theorem same2_0_0_192 : B2.Side73.cols_0_0_192.length = 192 := lengths same2_0_0_96 same2_0_96_192
private theorem same2_0_192_216 : B2.Side73.cols_0_192_216.length = 24 := rfl
private theorem same2_0_216_240 : B2.Side73.cols_0_216_240.length = 24 := rfl
private theorem same2_0_192_240 : B2.Side73.cols_0_192_240.length = 48 := lengths same2_0_192_216 same2_0_216_240
private theorem same2_0_240_264 : B2.Side73.cols_0_240_264.length = 24 := rfl
private theorem same2_0_264_288 : B2.Side73.cols_0_264_288.length = 24 := rfl
private theorem same2_0_240_288 : B2.Side73.cols_0_240_288.length = 48 := lengths same2_0_240_264 same2_0_264_288
private theorem same2_0_192_288 : B2.Side73.cols_0_192_288.length = 96 := lengths same2_0_192_240 same2_0_240_288
private theorem same2_0_288_312 : B2.Side73.cols_0_288_312.length = 24 := rfl
private theorem same2_0_312_336 : B2.Side73.cols_0_312_336.length = 24 := rfl
private theorem same2_0_288_336 : B2.Side73.cols_0_288_336.length = 48 := lengths same2_0_288_312 same2_0_312_336
private theorem same2_0_336_360 : B2.Side73.cols_0_336_360.length = 24 := rfl
private theorem same2_0_360_385 : B2.Side73.cols_0_360_385.length = 25 := rfl
private theorem same2_0_336_385 : B2.Side73.cols_0_336_385.length = 49 := lengths same2_0_336_360 same2_0_360_385
private theorem same2_0_288_385 : B2.Side73.cols_0_288_385.length = 97 := lengths same2_0_288_336 same2_0_336_385
private theorem same2_0_192_385 : B2.Side73.cols_0_192_385.length = 193 := lengths same2_0_192_288 same2_0_288_385
private theorem same2_0_0_385 : B2.Side73.cols_0_0_385.length = 385 := lengths same2_0_0_192 same2_0_192_385
private theorem size2 : (B2.Side73.cols_0_0_385.map (bar B2.base)).length = 385 := by rw [List.length_map]; exact same2_0_0_385
private theorem same3_0_0_23 : B3.Side73.cols_0_0_23.length = 23 := rfl
private theorem same3_0_23_46 : B3.Side73.cols_0_23_46.length = 23 := rfl
private theorem same3_0_0_46 : B3.Side73.cols_0_0_46.length = 46 := lengths same3_0_0_23 same3_0_23_46
private theorem same3_0_46_69 : B3.Side73.cols_0_46_69.length = 23 := rfl
private theorem same3_0_69_93 : B3.Side73.cols_0_69_93.length = 24 := rfl
private theorem same3_0_46_93 : B3.Side73.cols_0_46_93.length = 47 := lengths same3_0_46_69 same3_0_69_93
private theorem same3_0_0_93 : B3.Side73.cols_0_0_93.length = 93 := lengths same3_0_0_46 same3_0_46_93
private theorem same3_0_93_116 : B3.Side73.cols_0_93_116.length = 23 := rfl
private theorem same3_0_116_140 : B3.Side73.cols_0_116_140.length = 24 := rfl
private theorem same3_0_93_140 : B3.Side73.cols_0_93_140.length = 47 := lengths same3_0_93_116 same3_0_116_140
private theorem same3_0_140_163 : B3.Side73.cols_0_140_163.length = 23 := rfl
private theorem same3_0_163_187 : B3.Side73.cols_0_163_187.length = 24 := rfl
private theorem same3_0_140_187 : B3.Side73.cols_0_140_187.length = 47 := lengths same3_0_140_163 same3_0_163_187
private theorem same3_0_93_187 : B3.Side73.cols_0_93_187.length = 94 := lengths same3_0_93_140 same3_0_140_187
private theorem same3_0_0_187 : B3.Side73.cols_0_0_187.length = 187 := lengths same3_0_0_93 same3_0_93_187
private theorem same3_0_187_210 : B3.Side73.cols_0_187_210.length = 23 := rfl
private theorem same3_0_210_233 : B3.Side73.cols_0_210_233.length = 23 := rfl
private theorem same3_0_187_233 : B3.Side73.cols_0_187_233.length = 46 := lengths same3_0_187_210 same3_0_210_233
private theorem same3_0_233_256 : B3.Side73.cols_0_233_256.length = 23 := rfl
private theorem same3_0_256_280 : B3.Side73.cols_0_256_280.length = 24 := rfl
private theorem same3_0_233_280 : B3.Side73.cols_0_233_280.length = 47 := lengths same3_0_233_256 same3_0_256_280
private theorem same3_0_187_280 : B3.Side73.cols_0_187_280.length = 93 := lengths same3_0_187_233 same3_0_233_280
private theorem same3_0_280_303 : B3.Side73.cols_0_280_303.length = 23 := rfl
private theorem same3_0_303_327 : B3.Side73.cols_0_303_327.length = 24 := rfl
private theorem same3_0_280_327 : B3.Side73.cols_0_280_327.length = 47 := lengths same3_0_280_303 same3_0_303_327
private theorem same3_0_327_350 : B3.Side73.cols_0_327_350.length = 23 := rfl
private theorem same3_0_350_374 : B3.Side73.cols_0_350_374.length = 24 := rfl
private theorem same3_0_327_374 : B3.Side73.cols_0_327_374.length = 47 := lengths same3_0_327_350 same3_0_350_374
private theorem same3_0_280_374 : B3.Side73.cols_0_280_374.length = 94 := lengths same3_0_280_327 same3_0_327_374
private theorem same3_0_187_374 : B3.Side73.cols_0_187_374.length = 187 := lengths same3_0_187_280 same3_0_280_374
private theorem same3_0_0_374 : B3.Side73.cols_0_0_374.length = 374 := lengths same3_0_0_187 same3_0_187_374
private theorem size3 : (B3.Side73.cols_0_0_374.map (bar B3.base)).length = 374 := by rw [List.length_map]; exact same3_0_0_374
private theorem same4_0_0_30 : B4.Side73.cols_0_0_30.length = 30 := rfl
private theorem same4_0_30_60 : B4.Side73.cols_0_30_60.length = 30 := rfl
private theorem same4_0_0_60 : B4.Side73.cols_0_0_60.length = 60 := lengths same4_0_0_30 same4_0_30_60
private theorem size4 : (B4.Side73.cols_0_0_60.map (bar B4.base)).length = 60 := by rw [List.length_map]; exact same4_0_0_60
private theorem same5_0_0_25 : B5.Side73.cols_0_0_25.length = 25 := rfl
private theorem same5_0_25_50 : B5.Side73.cols_0_25_50.length = 25 := rfl
private theorem same5_0_0_50 : B5.Side73.cols_0_0_50.length = 50 := lengths same5_0_0_25 same5_0_25_50
private theorem size5 : (B5.Side73.cols_0_0_50.map (bar B5.base)).length = 50 := by rw [List.length_map]; exact same5_0_0_50
private theorem same6_0_0_25 : B6.Side73.cols_0_0_25.length = 25 := rfl
private theorem same6_0_25_50 : B6.Side73.cols_0_25_50.length = 25 := rfl
private theorem same6_0_0_50 : B6.Side73.cols_0_0_50.length = 50 := lengths same6_0_0_25 same6_0_25_50
private theorem size6 : (B6.Side73.cols_0_0_50.map (bar B6.base)).length = 50 := by rw [List.length_map]; exact same6_0_0_50
private theorem same7_0_0_24 : B7.Side73.cols_0_0_24.length = 24 := rfl
private theorem same7_0_24_49 : B7.Side73.cols_0_24_49.length = 25 := rfl
private theorem same7_0_0_49 : B7.Side73.cols_0_0_49.length = 49 := lengths same7_0_0_24 same7_0_24_49
private theorem size7 : (B7.Side73.cols_0_0_49.map (bar B7.base)).length = 49 := by rw [List.length_map]; exact same7_0_0_49
def big73 := (((B0.Side73.cols_0_0_395.map (bar B0.base)) ++ (B1.Side73.cols_0_0_385.map (bar B1.base))) ++ ((B2.Side73.cols_0_0_385.map (bar B2.base)) ++ (B3.Side73.cols_0_0_374.map (bar B3.base))))
private theorem lenbig : big73.length = 1539 := lengths (lengths size0 size1) (lengths size2 size3)
def tiny73 := (((B4.Side73.cols_0_0_60.map (bar B4.base)) ++ (B5.Side73.cols_0_0_50.map (bar B5.base))) ++ ((B6.Side73.cols_0_0_50.map (bar B6.base)) ++ (B7.Side73.cols_0_0_49.map (bar B7.base))))
private theorem lentiny : tiny73.length = 209 := lengths (lengths size4 size5) (lengths size6 size7)
def extra73 := row0_0_209.map (bar core)
def more73 := Spin42.After73B.row0_0_209.map (bar core)
def bases73 : Bars := ⟨big73,tiny73⟩
private theorem g0p0 : Share 0 false (B0.Side73.cols_0_0_395.map (bar B0.base)) B0.Side73.mass_0_0_395 := by
  exact share B0.ok B0.pass0 B0.Side73.proved_0_0_395
private theorem g1p0 : Share 0 false (B1.Side73.cols_0_0_385.map (bar B1.base)) B1.Side73.mass_0_0_385 := by
  exact share B1.ok B1.pass0 B1.Side73.proved_0_0_385
private theorem g2p0 : Share 0 false (B2.Side73.cols_0_0_385.map (bar B2.base)) B2.Side73.mass_0_0_385 := by
  exact share B2.ok B2.pass0 B2.Side73.proved_0_0_385
private theorem g3p0 : Share 0 false (B3.Side73.cols_0_0_374.map (bar B3.base)) B3.Side73.mass_0_0_374 := by
  exact share B3.ok B3.pass0 B3.Side73.proved_0_0_374
private theorem g4p0 : Share 0 true (B4.Side73.cols_0_0_60.map (bar B4.base)) B4.Side73.mass_0_0_60 := by
  exact share B4.ok B4.pass0 B4.Side73.proved_0_0_60
private theorem g5p0 : Share 0 true (B5.Side73.cols_0_0_50.map (bar B5.base)) B5.Side73.mass_0_0_50 := by
  exact share B5.ok B5.pass0 B5.Side73.proved_0_0_50
private theorem g6p0 : Share 0 true (B6.Side73.cols_0_0_50.map (bar B6.base)) B6.Side73.mass_0_0_50 := by
  exact share B6.ok B6.pass0 B6.Side73.proved_0_0_50
private theorem g7p0 : Share 0 true (B7.Side73.cols_0_0_49.map (bar B7.base)) B7.Side73.mass_0_0_49 := by
  exact share B7.ok B7.pass0 B7.Side73.proved_0_0_49
private theorem bigp0 : Share 0 false big73 (close4 B0.Side73.mass_0_0_395 B1.Side73.mass_0_0_385 B2.Side73.mass_0_0_385 B3.Side73.mass_0_0_374) :=
  assemble4 g0p0 g1p0 g2p0 g3p0
private theorem tinyp0 : Share 0 true tiny73 (close4 B4.Side73.mass_0_0_60 B5.Side73.mass_0_0_50 B6.Side73.mass_0_0_50 B7.Side73.mass_0_0_49) :=
  assemble4 g4p0 g5p0 g6p0 g7p0
private theorem signed0_0_0_26 : list0_0_0_26 = row0_0_26 := rfl
private theorem signed0_0_26_52 : list0_0_26_52 = row0_26_52 := rfl
private theorem signed0_0_0_52 : list0_0_0_52 = row0_0_52 := together signed0_0_0_26 signed0_0_26_52
private theorem signed0_0_52_78 : list0_0_52_78 = row0_52_78 := rfl
private theorem signed0_0_78_104 : list0_0_78_104 = row0_78_104 := rfl
private theorem signed0_0_52_104 : list0_0_52_104 = row0_52_104 := together signed0_0_52_78 signed0_0_78_104
private theorem signed0_0_0_104 : list0_0_0_104 = row0_0_104 := together signed0_0_0_52 signed0_0_52_104
private theorem signed0_0_104_130 : list0_0_104_130 = row0_104_130 := rfl
private theorem signed0_0_130_156 : list0_0_130_156 = row0_130_156 := rfl
private theorem signed0_0_104_156 : list0_0_104_156 = row0_104_156 := together signed0_0_104_130 signed0_0_130_156
private theorem signed0_0_156_182 : list0_0_156_182 = row0_156_182 := rfl
private theorem signed0_0_182_209 : list0_0_182_209 = row0_182_209 := rfl
private theorem signed0_0_156_209 : list0_0_156_209 = row0_156_209 := together signed0_0_156_182 signed0_0_182_209
private theorem signed0_0_104_209 : list0_0_104_209 = row0_104_209 := together signed0_0_104_156 signed0_0_156_209
private theorem signed0_0_0_209 : list0_0_0_209 = row0_0_209 := together signed0_0_0_104 signed0_0_104_209
private theorem run0_0_0_209 : Run route0 (trace route0 (zeros core)) core row0_0_209 pay0_0_0_209 := by
  rw [← signed0_0_0_209]
  exact stamp0_0_0_209
private theorem z0_0 : spin 0 0 extra73 ≡ pay0_0_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis0 fit0_0_209 path0 run0_0_0_209
private theorem signed0_1_0_26 : list0_1_0_26 = row1_0_26 := rfl
private theorem signed0_1_26_52 : list0_1_26_52 = row1_26_52 := rfl
private theorem signed0_1_0_52 : list0_1_0_52 = row1_0_52 := together signed0_1_0_26 signed0_1_26_52
private theorem signed0_1_52_78 : list0_1_52_78 = row1_52_78 := rfl
private theorem signed0_1_78_104 : list0_1_78_104 = row1_78_104 := rfl
private theorem signed0_1_52_104 : list0_1_52_104 = row1_52_104 := together signed0_1_52_78 signed0_1_78_104
private theorem signed0_1_0_104 : list0_1_0_104 = row1_0_104 := together signed0_1_0_52 signed0_1_52_104
private theorem signed0_1_104_130 : list0_1_104_130 = row1_104_130 := rfl
private theorem signed0_1_130_156 : list0_1_130_156 = row1_130_156 := rfl
private theorem signed0_1_104_156 : list0_1_104_156 = row1_104_156 := together signed0_1_104_130 signed0_1_130_156
private theorem signed0_1_156_182 : list0_1_156_182 = row1_156_182 := rfl
private theorem signed0_1_182_209 : list0_1_182_209 = row1_182_209 := rfl
private theorem signed0_1_156_209 : list0_1_156_209 = row1_156_209 := together signed0_1_156_182 signed0_1_182_209
private theorem signed0_1_104_209 : list0_1_104_209 = row1_104_209 := together signed0_1_104_156 signed0_1_156_209
private theorem signed0_1_0_209 : list0_1_0_209 = row1_0_209 := together signed0_1_0_104 signed0_1_104_209
private theorem run0_1_0_209 : Run route0 (trace route0 (zeros core)) core row1_0_209 pay0_1_0_209 := by
  rw [← signed0_1_0_209]
  exact stamp0_1_0_209
private theorem z0_1 : spin 0 1 extra73 ≡ pay0_1_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis1 fit1_0_209 path0 run0_1_0_209
private theorem signed0_2_0_26 : list0_2_0_26 = row2_0_26 := rfl
private theorem signed0_2_26_52 : list0_2_26_52 = row2_26_52 := rfl
private theorem signed0_2_0_52 : list0_2_0_52 = row2_0_52 := together signed0_2_0_26 signed0_2_26_52
private theorem signed0_2_52_78 : list0_2_52_78 = row2_52_78 := rfl
private theorem signed0_2_78_104 : list0_2_78_104 = row2_78_104 := rfl
private theorem signed0_2_52_104 : list0_2_52_104 = row2_52_104 := together signed0_2_52_78 signed0_2_78_104
private theorem signed0_2_0_104 : list0_2_0_104 = row2_0_104 := together signed0_2_0_52 signed0_2_52_104
private theorem signed0_2_104_130 : list0_2_104_130 = row2_104_130 := rfl
private theorem signed0_2_130_156 : list0_2_130_156 = row2_130_156 := rfl
private theorem signed0_2_104_156 : list0_2_104_156 = row2_104_156 := together signed0_2_104_130 signed0_2_130_156
private theorem signed0_2_156_182 : list0_2_156_182 = row2_156_182 := rfl
private theorem signed0_2_182_209 : list0_2_182_209 = row2_182_209 := rfl
private theorem signed0_2_156_209 : list0_2_156_209 = row2_156_209 := together signed0_2_156_182 signed0_2_182_209
private theorem signed0_2_104_209 : list0_2_104_209 = row2_104_209 := together signed0_2_104_156 signed0_2_156_209
private theorem signed0_2_0_209 : list0_2_0_209 = row2_0_209 := together signed0_2_0_104 signed0_2_104_209
private theorem run0_2_0_209 : Run route0 (trace route0 (zeros core)) core row2_0_209 pay0_2_0_209 := by
  rw [← signed0_2_0_209]
  exact stamp0_2_0_209
private theorem z0_2 : spin 0 2 extra73 ≡ pay0_2_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis2 fit2_0_209 path0 run0_2_0_209
private theorem signed0_3_0_26 : list0_3_0_26 = row3_0_26 := rfl
private theorem signed0_3_26_52 : list0_3_26_52 = row3_26_52 := rfl
private theorem signed0_3_0_52 : list0_3_0_52 = row3_0_52 := together signed0_3_0_26 signed0_3_26_52
private theorem signed0_3_52_78 : list0_3_52_78 = row3_52_78 := rfl
private theorem signed0_3_78_104 : list0_3_78_104 = row3_78_104 := rfl
private theorem signed0_3_52_104 : list0_3_52_104 = row3_52_104 := together signed0_3_52_78 signed0_3_78_104
private theorem signed0_3_0_104 : list0_3_0_104 = row3_0_104 := together signed0_3_0_52 signed0_3_52_104
private theorem signed0_3_104_130 : list0_3_104_130 = row3_104_130 := rfl
private theorem signed0_3_130_156 : list0_3_130_156 = row3_130_156 := rfl
private theorem signed0_3_104_156 : list0_3_104_156 = row3_104_156 := together signed0_3_104_130 signed0_3_130_156
private theorem signed0_3_156_182 : list0_3_156_182 = row3_156_182 := rfl
private theorem signed0_3_182_209 : list0_3_182_209 = row3_182_209 := rfl
private theorem signed0_3_156_209 : list0_3_156_209 = row3_156_209 := together signed0_3_156_182 signed0_3_182_209
private theorem signed0_3_104_209 : list0_3_104_209 = row3_104_209 := together signed0_3_104_156 signed0_3_156_209
private theorem signed0_3_0_209 : list0_3_0_209 = row3_0_209 := together signed0_3_0_104 signed0_3_104_209
private theorem run0_3_0_209 : Run route0 (trace route0 (zeros core)) core row3_0_209 pay0_3_0_209 := by
  rw [← signed0_3_0_209]
  exact stamp0_3_0_209
private theorem z0_3 : spin 0 3 extra73 ≡ pay0_3_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis3 fit3_0_209 path0 run0_3_0_209
private theorem signedB0_0_0_26 : Spin42.After73B.list0_0_0_26 = Spin42.After73B.row0_0_26 := rfl
private theorem signedB0_0_26_52 : Spin42.After73B.list0_0_26_52 = Spin42.After73B.row0_26_52 := rfl
private theorem signedB0_0_0_52 : Spin42.After73B.list0_0_0_52 = Spin42.After73B.row0_0_52 := together signedB0_0_0_26 signedB0_0_26_52
private theorem signedB0_0_52_78 : Spin42.After73B.list0_0_52_78 = Spin42.After73B.row0_52_78 := rfl
private theorem signedB0_0_78_104 : Spin42.After73B.list0_0_78_104 = Spin42.After73B.row0_78_104 := rfl
private theorem signedB0_0_52_104 : Spin42.After73B.list0_0_52_104 = Spin42.After73B.row0_52_104 := together signedB0_0_52_78 signedB0_0_78_104
private theorem signedB0_0_0_104 : Spin42.After73B.list0_0_0_104 = Spin42.After73B.row0_0_104 := together signedB0_0_0_52 signedB0_0_52_104
private theorem signedB0_0_104_130 : Spin42.After73B.list0_0_104_130 = Spin42.After73B.row0_104_130 := rfl
private theorem signedB0_0_130_156 : Spin42.After73B.list0_0_130_156 = Spin42.After73B.row0_130_156 := rfl
private theorem signedB0_0_104_156 : Spin42.After73B.list0_0_104_156 = Spin42.After73B.row0_104_156 := together signedB0_0_104_130 signedB0_0_130_156
private theorem signedB0_0_156_182 : Spin42.After73B.list0_0_156_182 = Spin42.After73B.row0_156_182 := rfl
private theorem signedB0_0_182_209 : Spin42.After73B.list0_0_182_209 = Spin42.After73B.row0_182_209 := rfl
private theorem signedB0_0_156_209 : Spin42.After73B.list0_0_156_209 = Spin42.After73B.row0_156_209 := together signedB0_0_156_182 signedB0_0_182_209
private theorem signedB0_0_104_209 : Spin42.After73B.list0_0_104_209 = Spin42.After73B.row0_104_209 := together signedB0_0_104_156 signedB0_0_156_209
private theorem signedB0_0_0_209 : Spin42.After73B.list0_0_0_209 = Spin42.After73B.row0_0_209 := together signedB0_0_0_104 signedB0_0_104_209
private theorem runB0_0_0_209 : Run route0 (trace route0 (zeros core)) core Spin42.After73B.row0_0_209 Spin42.After73B.pay0_0_0_209 := by
  rw [← signedB0_0_0_209]
  exact Spin42.After73B.stamp0_0_0_209
private theorem zB0_0 : spin 0 0 more73 ≡ Spin42.After73B.pay0_0_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis0 Spin42.After73B.fit0_0_209 path0 runB0_0_0_209
private theorem signedB0_1_0_26 : Spin42.After73B.list0_1_0_26 = Spin42.After73B.row1_0_26 := rfl
private theorem signedB0_1_26_52 : Spin42.After73B.list0_1_26_52 = Spin42.After73B.row1_26_52 := rfl
private theorem signedB0_1_0_52 : Spin42.After73B.list0_1_0_52 = Spin42.After73B.row1_0_52 := together signedB0_1_0_26 signedB0_1_26_52
private theorem signedB0_1_52_78 : Spin42.After73B.list0_1_52_78 = Spin42.After73B.row1_52_78 := rfl
private theorem signedB0_1_78_104 : Spin42.After73B.list0_1_78_104 = Spin42.After73B.row1_78_104 := rfl
private theorem signedB0_1_52_104 : Spin42.After73B.list0_1_52_104 = Spin42.After73B.row1_52_104 := together signedB0_1_52_78 signedB0_1_78_104
private theorem signedB0_1_0_104 : Spin42.After73B.list0_1_0_104 = Spin42.After73B.row1_0_104 := together signedB0_1_0_52 signedB0_1_52_104
private theorem signedB0_1_104_130 : Spin42.After73B.list0_1_104_130 = Spin42.After73B.row1_104_130 := rfl
private theorem signedB0_1_130_156 : Spin42.After73B.list0_1_130_156 = Spin42.After73B.row1_130_156 := rfl
private theorem signedB0_1_104_156 : Spin42.After73B.list0_1_104_156 = Spin42.After73B.row1_104_156 := together signedB0_1_104_130 signedB0_1_130_156
private theorem signedB0_1_156_182 : Spin42.After73B.list0_1_156_182 = Spin42.After73B.row1_156_182 := rfl
private theorem signedB0_1_182_209 : Spin42.After73B.list0_1_182_209 = Spin42.After73B.row1_182_209 := rfl
private theorem signedB0_1_156_209 : Spin42.After73B.list0_1_156_209 = Spin42.After73B.row1_156_209 := together signedB0_1_156_182 signedB0_1_182_209
private theorem signedB0_1_104_209 : Spin42.After73B.list0_1_104_209 = Spin42.After73B.row1_104_209 := together signedB0_1_104_156 signedB0_1_156_209
private theorem signedB0_1_0_209 : Spin42.After73B.list0_1_0_209 = Spin42.After73B.row1_0_209 := together signedB0_1_0_104 signedB0_1_104_209
private theorem runB0_1_0_209 : Run route0 (trace route0 (zeros core)) core Spin42.After73B.row1_0_209 Spin42.After73B.pay0_1_0_209 := by
  rw [← signedB0_1_0_209]
  exact Spin42.After73B.stamp0_1_0_209
private theorem zB0_1 : spin 0 1 more73 ≡ Spin42.After73B.pay0_1_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis1 Spin42.After73B.fit1_0_209 path0 runB0_1_0_209
private theorem signedB0_2_0_26 : Spin42.After73B.list0_2_0_26 = Spin42.After73B.row2_0_26 := rfl
private theorem signedB0_2_26_52 : Spin42.After73B.list0_2_26_52 = Spin42.After73B.row2_26_52 := rfl
private theorem signedB0_2_0_52 : Spin42.After73B.list0_2_0_52 = Spin42.After73B.row2_0_52 := together signedB0_2_0_26 signedB0_2_26_52
private theorem signedB0_2_52_78 : Spin42.After73B.list0_2_52_78 = Spin42.After73B.row2_52_78 := rfl
private theorem signedB0_2_78_104 : Spin42.After73B.list0_2_78_104 = Spin42.After73B.row2_78_104 := rfl
private theorem signedB0_2_52_104 : Spin42.After73B.list0_2_52_104 = Spin42.After73B.row2_52_104 := together signedB0_2_52_78 signedB0_2_78_104
private theorem signedB0_2_0_104 : Spin42.After73B.list0_2_0_104 = Spin42.After73B.row2_0_104 := together signedB0_2_0_52 signedB0_2_52_104
private theorem signedB0_2_104_130 : Spin42.After73B.list0_2_104_130 = Spin42.After73B.row2_104_130 := rfl
private theorem signedB0_2_130_156 : Spin42.After73B.list0_2_130_156 = Spin42.After73B.row2_130_156 := rfl
private theorem signedB0_2_104_156 : Spin42.After73B.list0_2_104_156 = Spin42.After73B.row2_104_156 := together signedB0_2_104_130 signedB0_2_130_156
private theorem signedB0_2_156_182 : Spin42.After73B.list0_2_156_182 = Spin42.After73B.row2_156_182 := rfl
private theorem signedB0_2_182_209 : Spin42.After73B.list0_2_182_209 = Spin42.After73B.row2_182_209 := rfl
private theorem signedB0_2_156_209 : Spin42.After73B.list0_2_156_209 = Spin42.After73B.row2_156_209 := together signedB0_2_156_182 signedB0_2_182_209
private theorem signedB0_2_104_209 : Spin42.After73B.list0_2_104_209 = Spin42.After73B.row2_104_209 := together signedB0_2_104_156 signedB0_2_156_209
private theorem signedB0_2_0_209 : Spin42.After73B.list0_2_0_209 = Spin42.After73B.row2_0_209 := together signedB0_2_0_104 signedB0_2_104_209
private theorem runB0_2_0_209 : Run route0 (trace route0 (zeros core)) core Spin42.After73B.row2_0_209 Spin42.After73B.pay0_2_0_209 := by
  rw [← signedB0_2_0_209]
  exact Spin42.After73B.stamp0_2_0_209
private theorem zB0_2 : spin 0 2 more73 ≡ Spin42.After73B.pay0_2_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis2 Spin42.After73B.fit2_0_209 path0 runB0_2_0_209
private theorem signedB0_3_0_26 : Spin42.After73B.list0_3_0_26 = Spin42.After73B.row3_0_26 := rfl
private theorem signedB0_3_26_52 : Spin42.After73B.list0_3_26_52 = Spin42.After73B.row3_26_52 := rfl
private theorem signedB0_3_0_52 : Spin42.After73B.list0_3_0_52 = Spin42.After73B.row3_0_52 := together signedB0_3_0_26 signedB0_3_26_52
private theorem signedB0_3_52_78 : Spin42.After73B.list0_3_52_78 = Spin42.After73B.row3_52_78 := rfl
private theorem signedB0_3_78_104 : Spin42.After73B.list0_3_78_104 = Spin42.After73B.row3_78_104 := rfl
private theorem signedB0_3_52_104 : Spin42.After73B.list0_3_52_104 = Spin42.After73B.row3_52_104 := together signedB0_3_52_78 signedB0_3_78_104
private theorem signedB0_3_0_104 : Spin42.After73B.list0_3_0_104 = Spin42.After73B.row3_0_104 := together signedB0_3_0_52 signedB0_3_52_104
private theorem signedB0_3_104_130 : Spin42.After73B.list0_3_104_130 = Spin42.After73B.row3_104_130 := rfl
private theorem signedB0_3_130_156 : Spin42.After73B.list0_3_130_156 = Spin42.After73B.row3_130_156 := rfl
private theorem signedB0_3_104_156 : Spin42.After73B.list0_3_104_156 = Spin42.After73B.row3_104_156 := together signedB0_3_104_130 signedB0_3_130_156
private theorem signedB0_3_156_182 : Spin42.After73B.list0_3_156_182 = Spin42.After73B.row3_156_182 := rfl
private theorem signedB0_3_182_209 : Spin42.After73B.list0_3_182_209 = Spin42.After73B.row3_182_209 := rfl
private theorem signedB0_3_156_209 : Spin42.After73B.list0_3_156_209 = Spin42.After73B.row3_156_209 := together signedB0_3_156_182 signedB0_3_182_209
private theorem signedB0_3_104_209 : Spin42.After73B.list0_3_104_209 = Spin42.After73B.row3_104_209 := together signedB0_3_104_156 signedB0_3_156_209
private theorem signedB0_3_0_209 : Spin42.After73B.list0_3_0_209 = Spin42.After73B.row3_0_209 := together signedB0_3_0_104 signedB0_3_104_209
private theorem runB0_3_0_209 : Run route0 (trace route0 (zeros core)) core Spin42.After73B.row3_0_209 Spin42.After73B.pay0_3_0_209 := by
  rw [← signedB0_3_0_209]
  exact Spin42.After73B.stamp0_3_0_209
private theorem zB0_3 : spin 0 3 more73 ≡ Spin42.After73B.pay0_3_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis3 Spin42.After73B.fit3_0_209 path0 runB0_3_0_209
private theorem shape73 : Good bases73 extra73 more73 := by
  have b := Spin42.bounded regularCore run0_0_0_209.fit
  have n : row0_0_209.length = 209 := rfl
  rw [n] at b
  have y := Spin42.bounded regularCore runB0_0_0_209.fit
  have m : Spin42.After73B.row0_0_209.length = 209 := rfl
  rw [m] at y
  exact ⟨⟨bigp0.ok,tinyp0.ok,le_of_eq_of_le lenbig (by decide),le_of_eq_of_le lentiny (by decide)⟩,b.1,b.2,y.1,y.2⟩
theorem pass0 : tested bases73 extra73 more73 0 :=
  pass invoice0 bigp0 tinyp0 z0_0 z0_1 z0_2 z0_3 zB0_0 zB0_1 zB0_2 zB0_3 shape73.frames (asCollection paid_0_0_23 rfl) checked0
#print axioms pass0
private theorem same0_1_0_24 : B0.Side73.cols_1_0_24 = B0.Side73.cols_0_0_24 := rfl
private theorem same0_1_24_49 : B0.Side73.cols_1_24_49 = B0.Side73.cols_0_24_49 := rfl
private theorem same0_1_0_49 : B0.Side73.cols_1_0_49 = B0.Side73.cols_0_0_49 := together same0_1_0_24 same0_1_24_49
private theorem same0_1_49_73 : B0.Side73.cols_1_49_73 = B0.Side73.cols_0_49_73 := rfl
private theorem same0_1_73_98 : B0.Side73.cols_1_73_98 = B0.Side73.cols_0_73_98 := rfl
private theorem same0_1_49_98 : B0.Side73.cols_1_49_98 = B0.Side73.cols_0_49_98 := together same0_1_49_73 same0_1_73_98
private theorem same0_1_0_98 : B0.Side73.cols_1_0_98 = B0.Side73.cols_0_0_98 := together same0_1_0_49 same0_1_49_98
private theorem same0_1_98_122 : B0.Side73.cols_1_98_122 = B0.Side73.cols_0_98_122 := rfl
private theorem same0_1_122_147 : B0.Side73.cols_1_122_147 = B0.Side73.cols_0_122_147 := rfl
private theorem same0_1_98_147 : B0.Side73.cols_1_98_147 = B0.Side73.cols_0_98_147 := together same0_1_98_122 same0_1_122_147
private theorem same0_1_147_172 : B0.Side73.cols_1_147_172 = B0.Side73.cols_0_147_172 := rfl
private theorem same0_1_172_197 : B0.Side73.cols_1_172_197 = B0.Side73.cols_0_172_197 := rfl
private theorem same0_1_147_197 : B0.Side73.cols_1_147_197 = B0.Side73.cols_0_147_197 := together same0_1_147_172 same0_1_172_197
private theorem same0_1_98_197 : B0.Side73.cols_1_98_197 = B0.Side73.cols_0_98_197 := together same0_1_98_147 same0_1_147_197
private theorem same0_1_0_197 : B0.Side73.cols_1_0_197 = B0.Side73.cols_0_0_197 := together same0_1_0_98 same0_1_98_197
private theorem same0_1_197_221 : B0.Side73.cols_1_197_221 = B0.Side73.cols_0_197_221 := rfl
private theorem same0_1_221_246 : B0.Side73.cols_1_221_246 = B0.Side73.cols_0_221_246 := rfl
private theorem same0_1_197_246 : B0.Side73.cols_1_197_246 = B0.Side73.cols_0_197_246 := together same0_1_197_221 same0_1_221_246
private theorem same0_1_246_271 : B0.Side73.cols_1_246_271 = B0.Side73.cols_0_246_271 := rfl
private theorem same0_1_271_296 : B0.Side73.cols_1_271_296 = B0.Side73.cols_0_271_296 := rfl
private theorem same0_1_246_296 : B0.Side73.cols_1_246_296 = B0.Side73.cols_0_246_296 := together same0_1_246_271 same0_1_271_296
private theorem same0_1_197_296 : B0.Side73.cols_1_197_296 = B0.Side73.cols_0_197_296 := together same0_1_197_246 same0_1_246_296
private theorem same0_1_296_320 : B0.Side73.cols_1_296_320 = B0.Side73.cols_0_296_320 := rfl
private theorem same0_1_320_345 : B0.Side73.cols_1_320_345 = B0.Side73.cols_0_320_345 := rfl
private theorem same0_1_296_345 : B0.Side73.cols_1_296_345 = B0.Side73.cols_0_296_345 := together same0_1_296_320 same0_1_320_345
private theorem same0_1_345_370 : B0.Side73.cols_1_345_370 = B0.Side73.cols_0_345_370 := rfl
private theorem same0_1_370_395 : B0.Side73.cols_1_370_395 = B0.Side73.cols_0_370_395 := rfl
private theorem same0_1_345_395 : B0.Side73.cols_1_345_395 = B0.Side73.cols_0_345_395 := together same0_1_345_370 same0_1_370_395
private theorem same0_1_296_395 : B0.Side73.cols_1_296_395 = B0.Side73.cols_0_296_395 := together same0_1_296_345 same0_1_345_395
private theorem same0_1_197_395 : B0.Side73.cols_1_197_395 = B0.Side73.cols_0_197_395 := together same0_1_197_296 same0_1_296_395
private theorem same0_1_0_395 : B0.Side73.cols_1_0_395 = B0.Side73.cols_0_0_395 := together same0_1_0_197 same0_1_197_395
private theorem g0p1 : Share 1 false (B0.Side73.cols_0_0_395.map (bar B0.base)) B0.Side73.mass_1_0_395 := by
  rw [← same0_1_0_395]
  exact share B0.ok B0.pass1 B0.Side73.proved_1_0_395
private theorem same1_1_0_24 : B1.Side73.cols_1_0_24 = B1.Side73.cols_0_0_24 := rfl
private theorem same1_1_24_48 : B1.Side73.cols_1_24_48 = B1.Side73.cols_0_24_48 := rfl
private theorem same1_1_0_48 : B1.Side73.cols_1_0_48 = B1.Side73.cols_0_0_48 := together same1_1_0_24 same1_1_24_48
private theorem same1_1_48_72 : B1.Side73.cols_1_48_72 = B1.Side73.cols_0_48_72 := rfl
private theorem same1_1_72_96 : B1.Side73.cols_1_72_96 = B1.Side73.cols_0_72_96 := rfl
private theorem same1_1_48_96 : B1.Side73.cols_1_48_96 = B1.Side73.cols_0_48_96 := together same1_1_48_72 same1_1_72_96
private theorem same1_1_0_96 : B1.Side73.cols_1_0_96 = B1.Side73.cols_0_0_96 := together same1_1_0_48 same1_1_48_96
private theorem same1_1_96_120 : B1.Side73.cols_1_96_120 = B1.Side73.cols_0_96_120 := rfl
private theorem same1_1_120_144 : B1.Side73.cols_1_120_144 = B1.Side73.cols_0_120_144 := rfl
private theorem same1_1_96_144 : B1.Side73.cols_1_96_144 = B1.Side73.cols_0_96_144 := together same1_1_96_120 same1_1_120_144
private theorem same1_1_144_168 : B1.Side73.cols_1_144_168 = B1.Side73.cols_0_144_168 := rfl
private theorem same1_1_168_192 : B1.Side73.cols_1_168_192 = B1.Side73.cols_0_168_192 := rfl
private theorem same1_1_144_192 : B1.Side73.cols_1_144_192 = B1.Side73.cols_0_144_192 := together same1_1_144_168 same1_1_168_192
private theorem same1_1_96_192 : B1.Side73.cols_1_96_192 = B1.Side73.cols_0_96_192 := together same1_1_96_144 same1_1_144_192
private theorem same1_1_0_192 : B1.Side73.cols_1_0_192 = B1.Side73.cols_0_0_192 := together same1_1_0_96 same1_1_96_192
private theorem same1_1_192_216 : B1.Side73.cols_1_192_216 = B1.Side73.cols_0_192_216 := rfl
private theorem same1_1_216_240 : B1.Side73.cols_1_216_240 = B1.Side73.cols_0_216_240 := rfl
private theorem same1_1_192_240 : B1.Side73.cols_1_192_240 = B1.Side73.cols_0_192_240 := together same1_1_192_216 same1_1_216_240
private theorem same1_1_240_264 : B1.Side73.cols_1_240_264 = B1.Side73.cols_0_240_264 := rfl
private theorem same1_1_264_288 : B1.Side73.cols_1_264_288 = B1.Side73.cols_0_264_288 := rfl
private theorem same1_1_240_288 : B1.Side73.cols_1_240_288 = B1.Side73.cols_0_240_288 := together same1_1_240_264 same1_1_264_288
private theorem same1_1_192_288 : B1.Side73.cols_1_192_288 = B1.Side73.cols_0_192_288 := together same1_1_192_240 same1_1_240_288
private theorem same1_1_288_312 : B1.Side73.cols_1_288_312 = B1.Side73.cols_0_288_312 := rfl
private theorem same1_1_312_336 : B1.Side73.cols_1_312_336 = B1.Side73.cols_0_312_336 := rfl
private theorem same1_1_288_336 : B1.Side73.cols_1_288_336 = B1.Side73.cols_0_288_336 := together same1_1_288_312 same1_1_312_336
private theorem same1_1_336_360 : B1.Side73.cols_1_336_360 = B1.Side73.cols_0_336_360 := rfl
private theorem same1_1_360_385 : B1.Side73.cols_1_360_385 = B1.Side73.cols_0_360_385 := rfl
private theorem same1_1_336_385 : B1.Side73.cols_1_336_385 = B1.Side73.cols_0_336_385 := together same1_1_336_360 same1_1_360_385
private theorem same1_1_288_385 : B1.Side73.cols_1_288_385 = B1.Side73.cols_0_288_385 := together same1_1_288_336 same1_1_336_385
private theorem same1_1_192_385 : B1.Side73.cols_1_192_385 = B1.Side73.cols_0_192_385 := together same1_1_192_288 same1_1_288_385
private theorem same1_1_0_385 : B1.Side73.cols_1_0_385 = B1.Side73.cols_0_0_385 := together same1_1_0_192 same1_1_192_385
private theorem g1p1 : Share 1 false (B1.Side73.cols_0_0_385.map (bar B1.base)) B1.Side73.mass_1_0_385 := by
  rw [← same1_1_0_385]
  exact share B1.ok B1.pass1 B1.Side73.proved_1_0_385
private theorem same2_1_0_24 : B2.Side73.cols_1_0_24 = B2.Side73.cols_0_0_24 := rfl
private theorem same2_1_24_48 : B2.Side73.cols_1_24_48 = B2.Side73.cols_0_24_48 := rfl
private theorem same2_1_0_48 : B2.Side73.cols_1_0_48 = B2.Side73.cols_0_0_48 := together same2_1_0_24 same2_1_24_48
private theorem same2_1_48_72 : B2.Side73.cols_1_48_72 = B2.Side73.cols_0_48_72 := rfl
private theorem same2_1_72_96 : B2.Side73.cols_1_72_96 = B2.Side73.cols_0_72_96 := rfl
private theorem same2_1_48_96 : B2.Side73.cols_1_48_96 = B2.Side73.cols_0_48_96 := together same2_1_48_72 same2_1_72_96
private theorem same2_1_0_96 : B2.Side73.cols_1_0_96 = B2.Side73.cols_0_0_96 := together same2_1_0_48 same2_1_48_96
private theorem same2_1_96_120 : B2.Side73.cols_1_96_120 = B2.Side73.cols_0_96_120 := rfl
private theorem same2_1_120_144 : B2.Side73.cols_1_120_144 = B2.Side73.cols_0_120_144 := rfl
private theorem same2_1_96_144 : B2.Side73.cols_1_96_144 = B2.Side73.cols_0_96_144 := together same2_1_96_120 same2_1_120_144
private theorem same2_1_144_168 : B2.Side73.cols_1_144_168 = B2.Side73.cols_0_144_168 := rfl
private theorem same2_1_168_192 : B2.Side73.cols_1_168_192 = B2.Side73.cols_0_168_192 := rfl
private theorem same2_1_144_192 : B2.Side73.cols_1_144_192 = B2.Side73.cols_0_144_192 := together same2_1_144_168 same2_1_168_192
private theorem same2_1_96_192 : B2.Side73.cols_1_96_192 = B2.Side73.cols_0_96_192 := together same2_1_96_144 same2_1_144_192
private theorem same2_1_0_192 : B2.Side73.cols_1_0_192 = B2.Side73.cols_0_0_192 := together same2_1_0_96 same2_1_96_192
private theorem same2_1_192_216 : B2.Side73.cols_1_192_216 = B2.Side73.cols_0_192_216 := rfl
private theorem same2_1_216_240 : B2.Side73.cols_1_216_240 = B2.Side73.cols_0_216_240 := rfl
private theorem same2_1_192_240 : B2.Side73.cols_1_192_240 = B2.Side73.cols_0_192_240 := together same2_1_192_216 same2_1_216_240
private theorem same2_1_240_264 : B2.Side73.cols_1_240_264 = B2.Side73.cols_0_240_264 := rfl
private theorem same2_1_264_288 : B2.Side73.cols_1_264_288 = B2.Side73.cols_0_264_288 := rfl
private theorem same2_1_240_288 : B2.Side73.cols_1_240_288 = B2.Side73.cols_0_240_288 := together same2_1_240_264 same2_1_264_288
private theorem same2_1_192_288 : B2.Side73.cols_1_192_288 = B2.Side73.cols_0_192_288 := together same2_1_192_240 same2_1_240_288
private theorem same2_1_288_312 : B2.Side73.cols_1_288_312 = B2.Side73.cols_0_288_312 := rfl
private theorem same2_1_312_336 : B2.Side73.cols_1_312_336 = B2.Side73.cols_0_312_336 := rfl
private theorem same2_1_288_336 : B2.Side73.cols_1_288_336 = B2.Side73.cols_0_288_336 := together same2_1_288_312 same2_1_312_336
private theorem same2_1_336_360 : B2.Side73.cols_1_336_360 = B2.Side73.cols_0_336_360 := rfl
private theorem same2_1_360_385 : B2.Side73.cols_1_360_385 = B2.Side73.cols_0_360_385 := rfl
private theorem same2_1_336_385 : B2.Side73.cols_1_336_385 = B2.Side73.cols_0_336_385 := together same2_1_336_360 same2_1_360_385
private theorem same2_1_288_385 : B2.Side73.cols_1_288_385 = B2.Side73.cols_0_288_385 := together same2_1_288_336 same2_1_336_385
private theorem same2_1_192_385 : B2.Side73.cols_1_192_385 = B2.Side73.cols_0_192_385 := together same2_1_192_288 same2_1_288_385
private theorem same2_1_0_385 : B2.Side73.cols_1_0_385 = B2.Side73.cols_0_0_385 := together same2_1_0_192 same2_1_192_385
private theorem g2p1 : Share 1 false (B2.Side73.cols_0_0_385.map (bar B2.base)) B2.Side73.mass_1_0_385 := by
  rw [← same2_1_0_385]
  exact share B2.ok B2.pass1 B2.Side73.proved_1_0_385
private theorem same3_1_0_23 : B3.Side73.cols_1_0_23 = B3.Side73.cols_0_0_23 := rfl
private theorem same3_1_23_46 : B3.Side73.cols_1_23_46 = B3.Side73.cols_0_23_46 := rfl
private theorem same3_1_0_46 : B3.Side73.cols_1_0_46 = B3.Side73.cols_0_0_46 := together same3_1_0_23 same3_1_23_46
private theorem same3_1_46_69 : B3.Side73.cols_1_46_69 = B3.Side73.cols_0_46_69 := rfl
private theorem same3_1_69_93 : B3.Side73.cols_1_69_93 = B3.Side73.cols_0_69_93 := rfl
private theorem same3_1_46_93 : B3.Side73.cols_1_46_93 = B3.Side73.cols_0_46_93 := together same3_1_46_69 same3_1_69_93
private theorem same3_1_0_93 : B3.Side73.cols_1_0_93 = B3.Side73.cols_0_0_93 := together same3_1_0_46 same3_1_46_93
private theorem same3_1_93_116 : B3.Side73.cols_1_93_116 = B3.Side73.cols_0_93_116 := rfl
private theorem same3_1_116_140 : B3.Side73.cols_1_116_140 = B3.Side73.cols_0_116_140 := rfl
private theorem same3_1_93_140 : B3.Side73.cols_1_93_140 = B3.Side73.cols_0_93_140 := together same3_1_93_116 same3_1_116_140
private theorem same3_1_140_163 : B3.Side73.cols_1_140_163 = B3.Side73.cols_0_140_163 := rfl
private theorem same3_1_163_187 : B3.Side73.cols_1_163_187 = B3.Side73.cols_0_163_187 := rfl
private theorem same3_1_140_187 : B3.Side73.cols_1_140_187 = B3.Side73.cols_0_140_187 := together same3_1_140_163 same3_1_163_187
private theorem same3_1_93_187 : B3.Side73.cols_1_93_187 = B3.Side73.cols_0_93_187 := together same3_1_93_140 same3_1_140_187
private theorem same3_1_0_187 : B3.Side73.cols_1_0_187 = B3.Side73.cols_0_0_187 := together same3_1_0_93 same3_1_93_187
private theorem same3_1_187_210 : B3.Side73.cols_1_187_210 = B3.Side73.cols_0_187_210 := rfl
private theorem same3_1_210_233 : B3.Side73.cols_1_210_233 = B3.Side73.cols_0_210_233 := rfl
private theorem same3_1_187_233 : B3.Side73.cols_1_187_233 = B3.Side73.cols_0_187_233 := together same3_1_187_210 same3_1_210_233
private theorem same3_1_233_256 : B3.Side73.cols_1_233_256 = B3.Side73.cols_0_233_256 := rfl
private theorem same3_1_256_280 : B3.Side73.cols_1_256_280 = B3.Side73.cols_0_256_280 := rfl
private theorem same3_1_233_280 : B3.Side73.cols_1_233_280 = B3.Side73.cols_0_233_280 := together same3_1_233_256 same3_1_256_280
private theorem same3_1_187_280 : B3.Side73.cols_1_187_280 = B3.Side73.cols_0_187_280 := together same3_1_187_233 same3_1_233_280
private theorem same3_1_280_303 : B3.Side73.cols_1_280_303 = B3.Side73.cols_0_280_303 := rfl
private theorem same3_1_303_327 : B3.Side73.cols_1_303_327 = B3.Side73.cols_0_303_327 := rfl
private theorem same3_1_280_327 : B3.Side73.cols_1_280_327 = B3.Side73.cols_0_280_327 := together same3_1_280_303 same3_1_303_327
private theorem same3_1_327_350 : B3.Side73.cols_1_327_350 = B3.Side73.cols_0_327_350 := rfl
private theorem same3_1_350_374 : B3.Side73.cols_1_350_374 = B3.Side73.cols_0_350_374 := rfl
private theorem same3_1_327_374 : B3.Side73.cols_1_327_374 = B3.Side73.cols_0_327_374 := together same3_1_327_350 same3_1_350_374
private theorem same3_1_280_374 : B3.Side73.cols_1_280_374 = B3.Side73.cols_0_280_374 := together same3_1_280_327 same3_1_327_374
private theorem same3_1_187_374 : B3.Side73.cols_1_187_374 = B3.Side73.cols_0_187_374 := together same3_1_187_280 same3_1_280_374
private theorem same3_1_0_374 : B3.Side73.cols_1_0_374 = B3.Side73.cols_0_0_374 := together same3_1_0_187 same3_1_187_374
private theorem g3p1 : Share 1 false (B3.Side73.cols_0_0_374.map (bar B3.base)) B3.Side73.mass_1_0_374 := by
  rw [← same3_1_0_374]
  exact share B3.ok B3.pass1 B3.Side73.proved_1_0_374
private theorem same4_1_0_30 : B4.Side73.cols_1_0_30 = B4.Side73.cols_0_0_30 := rfl
private theorem same4_1_30_60 : B4.Side73.cols_1_30_60 = B4.Side73.cols_0_30_60 := rfl
private theorem same4_1_0_60 : B4.Side73.cols_1_0_60 = B4.Side73.cols_0_0_60 := together same4_1_0_30 same4_1_30_60
private theorem g4p1 : Share 1 true (B4.Side73.cols_0_0_60.map (bar B4.base)) B4.Side73.mass_1_0_60 := by
  rw [← same4_1_0_60]
  exact share B4.ok B4.pass1 B4.Side73.proved_1_0_60
private theorem same5_1_0_25 : B5.Side73.cols_1_0_25 = B5.Side73.cols_0_0_25 := rfl
private theorem same5_1_25_50 : B5.Side73.cols_1_25_50 = B5.Side73.cols_0_25_50 := rfl
private theorem same5_1_0_50 : B5.Side73.cols_1_0_50 = B5.Side73.cols_0_0_50 := together same5_1_0_25 same5_1_25_50
private theorem g5p1 : Share 1 true (B5.Side73.cols_0_0_50.map (bar B5.base)) B5.Side73.mass_1_0_50 := by
  rw [← same5_1_0_50]
  exact share B5.ok B5.pass1 B5.Side73.proved_1_0_50
private theorem same6_1_0_25 : B6.Side73.cols_1_0_25 = B6.Side73.cols_0_0_25 := rfl
private theorem same6_1_25_50 : B6.Side73.cols_1_25_50 = B6.Side73.cols_0_25_50 := rfl
private theorem same6_1_0_50 : B6.Side73.cols_1_0_50 = B6.Side73.cols_0_0_50 := together same6_1_0_25 same6_1_25_50
private theorem g6p1 : Share 1 true (B6.Side73.cols_0_0_50.map (bar B6.base)) B6.Side73.mass_1_0_50 := by
  rw [← same6_1_0_50]
  exact share B6.ok B6.pass1 B6.Side73.proved_1_0_50
private theorem same7_1_0_24 : B7.Side73.cols_1_0_24 = B7.Side73.cols_0_0_24 := rfl
private theorem same7_1_24_49 : B7.Side73.cols_1_24_49 = B7.Side73.cols_0_24_49 := rfl
private theorem same7_1_0_49 : B7.Side73.cols_1_0_49 = B7.Side73.cols_0_0_49 := together same7_1_0_24 same7_1_24_49
private theorem g7p1 : Share 1 true (B7.Side73.cols_0_0_49.map (bar B7.base)) B7.Side73.mass_1_0_49 := by
  rw [← same7_1_0_49]
  exact share B7.ok B7.pass1 B7.Side73.proved_1_0_49
private theorem bigp1 : Share 1 false big73 (close4 B0.Side73.mass_1_0_395 B1.Side73.mass_1_0_385 B2.Side73.mass_1_0_385 B3.Side73.mass_1_0_374) :=
  assemble4 g0p1 g1p1 g2p1 g3p1
private theorem tinyp1 : Share 1 true tiny73 (close4 B4.Side73.mass_1_0_60 B5.Side73.mass_1_0_50 B6.Side73.mass_1_0_50 B7.Side73.mass_1_0_49) :=
  assemble4 g4p1 g5p1 g6p1 g7p1
private theorem signed1_0_0_26 : list1_0_0_26 = row0_0_26 := rfl
private theorem signed1_0_26_52 : list1_0_26_52 = row0_26_52 := rfl
private theorem signed1_0_0_52 : list1_0_0_52 = row0_0_52 := together signed1_0_0_26 signed1_0_26_52
private theorem signed1_0_52_78 : list1_0_52_78 = row0_52_78 := rfl
private theorem signed1_0_78_104 : list1_0_78_104 = row0_78_104 := rfl
private theorem signed1_0_52_104 : list1_0_52_104 = row0_52_104 := together signed1_0_52_78 signed1_0_78_104
private theorem signed1_0_0_104 : list1_0_0_104 = row0_0_104 := together signed1_0_0_52 signed1_0_52_104
private theorem signed1_0_104_130 : list1_0_104_130 = row0_104_130 := rfl
private theorem signed1_0_130_156 : list1_0_130_156 = row0_130_156 := rfl
private theorem signed1_0_104_156 : list1_0_104_156 = row0_104_156 := together signed1_0_104_130 signed1_0_130_156
private theorem signed1_0_156_182 : list1_0_156_182 = row0_156_182 := rfl
private theorem signed1_0_182_209 : list1_0_182_209 = row0_182_209 := rfl
private theorem signed1_0_156_209 : list1_0_156_209 = row0_156_209 := together signed1_0_156_182 signed1_0_182_209
private theorem signed1_0_104_209 : list1_0_104_209 = row0_104_209 := together signed1_0_104_156 signed1_0_156_209
private theorem signed1_0_0_209 : list1_0_0_209 = row0_0_209 := together signed1_0_0_104 signed1_0_104_209
private theorem run1_0_0_209 : Run route1 (trace route1 (zeros core)) core row0_0_209 pay1_0_0_209 := by
  rw [← signed1_0_0_209]
  exact stamp1_0_0_209
private theorem z1_0 : spin 1 0 extra73 ≡ pay1_0_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis0 fit0_0_209 path1 run1_0_0_209
private theorem signed1_1_0_26 : list1_1_0_26 = row1_0_26 := rfl
private theorem signed1_1_26_52 : list1_1_26_52 = row1_26_52 := rfl
private theorem signed1_1_0_52 : list1_1_0_52 = row1_0_52 := together signed1_1_0_26 signed1_1_26_52
private theorem signed1_1_52_78 : list1_1_52_78 = row1_52_78 := rfl
private theorem signed1_1_78_104 : list1_1_78_104 = row1_78_104 := rfl
private theorem signed1_1_52_104 : list1_1_52_104 = row1_52_104 := together signed1_1_52_78 signed1_1_78_104
private theorem signed1_1_0_104 : list1_1_0_104 = row1_0_104 := together signed1_1_0_52 signed1_1_52_104
private theorem signed1_1_104_130 : list1_1_104_130 = row1_104_130 := rfl
private theorem signed1_1_130_156 : list1_1_130_156 = row1_130_156 := rfl
private theorem signed1_1_104_156 : list1_1_104_156 = row1_104_156 := together signed1_1_104_130 signed1_1_130_156
private theorem signed1_1_156_182 : list1_1_156_182 = row1_156_182 := rfl
private theorem signed1_1_182_209 : list1_1_182_209 = row1_182_209 := rfl
private theorem signed1_1_156_209 : list1_1_156_209 = row1_156_209 := together signed1_1_156_182 signed1_1_182_209
private theorem signed1_1_104_209 : list1_1_104_209 = row1_104_209 := together signed1_1_104_156 signed1_1_156_209
private theorem signed1_1_0_209 : list1_1_0_209 = row1_0_209 := together signed1_1_0_104 signed1_1_104_209
private theorem run1_1_0_209 : Run route1 (trace route1 (zeros core)) core row1_0_209 pay1_1_0_209 := by
  rw [← signed1_1_0_209]
  exact stamp1_1_0_209
private theorem z1_1 : spin 1 1 extra73 ≡ pay1_1_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis1 fit1_0_209 path1 run1_1_0_209
private theorem signed1_2_0_26 : list1_2_0_26 = row2_0_26 := rfl
private theorem signed1_2_26_52 : list1_2_26_52 = row2_26_52 := rfl
private theorem signed1_2_0_52 : list1_2_0_52 = row2_0_52 := together signed1_2_0_26 signed1_2_26_52
private theorem signed1_2_52_78 : list1_2_52_78 = row2_52_78 := rfl
private theorem signed1_2_78_104 : list1_2_78_104 = row2_78_104 := rfl
private theorem signed1_2_52_104 : list1_2_52_104 = row2_52_104 := together signed1_2_52_78 signed1_2_78_104
private theorem signed1_2_0_104 : list1_2_0_104 = row2_0_104 := together signed1_2_0_52 signed1_2_52_104
private theorem signed1_2_104_130 : list1_2_104_130 = row2_104_130 := rfl
private theorem signed1_2_130_156 : list1_2_130_156 = row2_130_156 := rfl
private theorem signed1_2_104_156 : list1_2_104_156 = row2_104_156 := together signed1_2_104_130 signed1_2_130_156
private theorem signed1_2_156_182 : list1_2_156_182 = row2_156_182 := rfl
private theorem signed1_2_182_209 : list1_2_182_209 = row2_182_209 := rfl
private theorem signed1_2_156_209 : list1_2_156_209 = row2_156_209 := together signed1_2_156_182 signed1_2_182_209
private theorem signed1_2_104_209 : list1_2_104_209 = row2_104_209 := together signed1_2_104_156 signed1_2_156_209
private theorem signed1_2_0_209 : list1_2_0_209 = row2_0_209 := together signed1_2_0_104 signed1_2_104_209
private theorem run1_2_0_209 : Run route1 (trace route1 (zeros core)) core row2_0_209 pay1_2_0_209 := by
  rw [← signed1_2_0_209]
  exact stamp1_2_0_209
private theorem z1_2 : spin 1 2 extra73 ≡ pay1_2_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis2 fit2_0_209 path1 run1_2_0_209
private theorem signed1_3_0_26 : list1_3_0_26 = row3_0_26 := rfl
private theorem signed1_3_26_52 : list1_3_26_52 = row3_26_52 := rfl
private theorem signed1_3_0_52 : list1_3_0_52 = row3_0_52 := together signed1_3_0_26 signed1_3_26_52
private theorem signed1_3_52_78 : list1_3_52_78 = row3_52_78 := rfl
private theorem signed1_3_78_104 : list1_3_78_104 = row3_78_104 := rfl
private theorem signed1_3_52_104 : list1_3_52_104 = row3_52_104 := together signed1_3_52_78 signed1_3_78_104
private theorem signed1_3_0_104 : list1_3_0_104 = row3_0_104 := together signed1_3_0_52 signed1_3_52_104
private theorem signed1_3_104_130 : list1_3_104_130 = row3_104_130 := rfl
private theorem signed1_3_130_156 : list1_3_130_156 = row3_130_156 := rfl
private theorem signed1_3_104_156 : list1_3_104_156 = row3_104_156 := together signed1_3_104_130 signed1_3_130_156
private theorem signed1_3_156_182 : list1_3_156_182 = row3_156_182 := rfl
private theorem signed1_3_182_209 : list1_3_182_209 = row3_182_209 := rfl
private theorem signed1_3_156_209 : list1_3_156_209 = row3_156_209 := together signed1_3_156_182 signed1_3_182_209
private theorem signed1_3_104_209 : list1_3_104_209 = row3_104_209 := together signed1_3_104_156 signed1_3_156_209
private theorem signed1_3_0_209 : list1_3_0_209 = row3_0_209 := together signed1_3_0_104 signed1_3_104_209
private theorem run1_3_0_209 : Run route1 (trace route1 (zeros core)) core row3_0_209 pay1_3_0_209 := by
  rw [← signed1_3_0_209]
  exact stamp1_3_0_209
private theorem z1_3 : spin 1 3 extra73 ≡ pay1_3_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis3 fit3_0_209 path1 run1_3_0_209
private theorem signedB1_0_0_26 : Spin42.After73B.list1_0_0_26 = Spin42.After73B.row0_0_26 := rfl
private theorem signedB1_0_26_52 : Spin42.After73B.list1_0_26_52 = Spin42.After73B.row0_26_52 := rfl
private theorem signedB1_0_0_52 : Spin42.After73B.list1_0_0_52 = Spin42.After73B.row0_0_52 := together signedB1_0_0_26 signedB1_0_26_52
private theorem signedB1_0_52_78 : Spin42.After73B.list1_0_52_78 = Spin42.After73B.row0_52_78 := rfl
private theorem signedB1_0_78_104 : Spin42.After73B.list1_0_78_104 = Spin42.After73B.row0_78_104 := rfl
private theorem signedB1_0_52_104 : Spin42.After73B.list1_0_52_104 = Spin42.After73B.row0_52_104 := together signedB1_0_52_78 signedB1_0_78_104
private theorem signedB1_0_0_104 : Spin42.After73B.list1_0_0_104 = Spin42.After73B.row0_0_104 := together signedB1_0_0_52 signedB1_0_52_104
private theorem signedB1_0_104_130 : Spin42.After73B.list1_0_104_130 = Spin42.After73B.row0_104_130 := rfl
private theorem signedB1_0_130_156 : Spin42.After73B.list1_0_130_156 = Spin42.After73B.row0_130_156 := rfl
private theorem signedB1_0_104_156 : Spin42.After73B.list1_0_104_156 = Spin42.After73B.row0_104_156 := together signedB1_0_104_130 signedB1_0_130_156
private theorem signedB1_0_156_182 : Spin42.After73B.list1_0_156_182 = Spin42.After73B.row0_156_182 := rfl
private theorem signedB1_0_182_209 : Spin42.After73B.list1_0_182_209 = Spin42.After73B.row0_182_209 := rfl
private theorem signedB1_0_156_209 : Spin42.After73B.list1_0_156_209 = Spin42.After73B.row0_156_209 := together signedB1_0_156_182 signedB1_0_182_209
private theorem signedB1_0_104_209 : Spin42.After73B.list1_0_104_209 = Spin42.After73B.row0_104_209 := together signedB1_0_104_156 signedB1_0_156_209
private theorem signedB1_0_0_209 : Spin42.After73B.list1_0_0_209 = Spin42.After73B.row0_0_209 := together signedB1_0_0_104 signedB1_0_104_209
private theorem runB1_0_0_209 : Run route1 (trace route1 (zeros core)) core Spin42.After73B.row0_0_209 Spin42.After73B.pay1_0_0_209 := by
  rw [← signedB1_0_0_209]
  exact Spin42.After73B.stamp1_0_0_209
private theorem zB1_0 : spin 1 0 more73 ≡ Spin42.After73B.pay1_0_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis0 Spin42.After73B.fit0_0_209 path1 runB1_0_0_209
private theorem signedB1_1_0_26 : Spin42.After73B.list1_1_0_26 = Spin42.After73B.row1_0_26 := rfl
private theorem signedB1_1_26_52 : Spin42.After73B.list1_1_26_52 = Spin42.After73B.row1_26_52 := rfl
private theorem signedB1_1_0_52 : Spin42.After73B.list1_1_0_52 = Spin42.After73B.row1_0_52 := together signedB1_1_0_26 signedB1_1_26_52
private theorem signedB1_1_52_78 : Spin42.After73B.list1_1_52_78 = Spin42.After73B.row1_52_78 := rfl
private theorem signedB1_1_78_104 : Spin42.After73B.list1_1_78_104 = Spin42.After73B.row1_78_104 := rfl
private theorem signedB1_1_52_104 : Spin42.After73B.list1_1_52_104 = Spin42.After73B.row1_52_104 := together signedB1_1_52_78 signedB1_1_78_104
private theorem signedB1_1_0_104 : Spin42.After73B.list1_1_0_104 = Spin42.After73B.row1_0_104 := together signedB1_1_0_52 signedB1_1_52_104
private theorem signedB1_1_104_130 : Spin42.After73B.list1_1_104_130 = Spin42.After73B.row1_104_130 := rfl
private theorem signedB1_1_130_156 : Spin42.After73B.list1_1_130_156 = Spin42.After73B.row1_130_156 := rfl
private theorem signedB1_1_104_156 : Spin42.After73B.list1_1_104_156 = Spin42.After73B.row1_104_156 := together signedB1_1_104_130 signedB1_1_130_156
private theorem signedB1_1_156_182 : Spin42.After73B.list1_1_156_182 = Spin42.After73B.row1_156_182 := rfl
private theorem signedB1_1_182_209 : Spin42.After73B.list1_1_182_209 = Spin42.After73B.row1_182_209 := rfl
private theorem signedB1_1_156_209 : Spin42.After73B.list1_1_156_209 = Spin42.After73B.row1_156_209 := together signedB1_1_156_182 signedB1_1_182_209
private theorem signedB1_1_104_209 : Spin42.After73B.list1_1_104_209 = Spin42.After73B.row1_104_209 := together signedB1_1_104_156 signedB1_1_156_209
private theorem signedB1_1_0_209 : Spin42.After73B.list1_1_0_209 = Spin42.After73B.row1_0_209 := together signedB1_1_0_104 signedB1_1_104_209
private theorem runB1_1_0_209 : Run route1 (trace route1 (zeros core)) core Spin42.After73B.row1_0_209 Spin42.After73B.pay1_1_0_209 := by
  rw [← signedB1_1_0_209]
  exact Spin42.After73B.stamp1_1_0_209
private theorem zB1_1 : spin 1 1 more73 ≡ Spin42.After73B.pay1_1_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis1 Spin42.After73B.fit1_0_209 path1 runB1_1_0_209
private theorem signedB1_2_0_26 : Spin42.After73B.list1_2_0_26 = Spin42.After73B.row2_0_26 := rfl
private theorem signedB1_2_26_52 : Spin42.After73B.list1_2_26_52 = Spin42.After73B.row2_26_52 := rfl
private theorem signedB1_2_0_52 : Spin42.After73B.list1_2_0_52 = Spin42.After73B.row2_0_52 := together signedB1_2_0_26 signedB1_2_26_52
private theorem signedB1_2_52_78 : Spin42.After73B.list1_2_52_78 = Spin42.After73B.row2_52_78 := rfl
private theorem signedB1_2_78_104 : Spin42.After73B.list1_2_78_104 = Spin42.After73B.row2_78_104 := rfl
private theorem signedB1_2_52_104 : Spin42.After73B.list1_2_52_104 = Spin42.After73B.row2_52_104 := together signedB1_2_52_78 signedB1_2_78_104
private theorem signedB1_2_0_104 : Spin42.After73B.list1_2_0_104 = Spin42.After73B.row2_0_104 := together signedB1_2_0_52 signedB1_2_52_104
private theorem signedB1_2_104_130 : Spin42.After73B.list1_2_104_130 = Spin42.After73B.row2_104_130 := rfl
private theorem signedB1_2_130_156 : Spin42.After73B.list1_2_130_156 = Spin42.After73B.row2_130_156 := rfl
private theorem signedB1_2_104_156 : Spin42.After73B.list1_2_104_156 = Spin42.After73B.row2_104_156 := together signedB1_2_104_130 signedB1_2_130_156
private theorem signedB1_2_156_182 : Spin42.After73B.list1_2_156_182 = Spin42.After73B.row2_156_182 := rfl
private theorem signedB1_2_182_209 : Spin42.After73B.list1_2_182_209 = Spin42.After73B.row2_182_209 := rfl
private theorem signedB1_2_156_209 : Spin42.After73B.list1_2_156_209 = Spin42.After73B.row2_156_209 := together signedB1_2_156_182 signedB1_2_182_209
private theorem signedB1_2_104_209 : Spin42.After73B.list1_2_104_209 = Spin42.After73B.row2_104_209 := together signedB1_2_104_156 signedB1_2_156_209
private theorem signedB1_2_0_209 : Spin42.After73B.list1_2_0_209 = Spin42.After73B.row2_0_209 := together signedB1_2_0_104 signedB1_2_104_209
private theorem runB1_2_0_209 : Run route1 (trace route1 (zeros core)) core Spin42.After73B.row2_0_209 Spin42.After73B.pay1_2_0_209 := by
  rw [← signedB1_2_0_209]
  exact Spin42.After73B.stamp1_2_0_209
private theorem zB1_2 : spin 1 2 more73 ≡ Spin42.After73B.pay1_2_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis2 Spin42.After73B.fit2_0_209 path1 runB1_2_0_209
private theorem signedB1_3_0_26 : Spin42.After73B.list1_3_0_26 = Spin42.After73B.row3_0_26 := rfl
private theorem signedB1_3_26_52 : Spin42.After73B.list1_3_26_52 = Spin42.After73B.row3_26_52 := rfl
private theorem signedB1_3_0_52 : Spin42.After73B.list1_3_0_52 = Spin42.After73B.row3_0_52 := together signedB1_3_0_26 signedB1_3_26_52
private theorem signedB1_3_52_78 : Spin42.After73B.list1_3_52_78 = Spin42.After73B.row3_52_78 := rfl
private theorem signedB1_3_78_104 : Spin42.After73B.list1_3_78_104 = Spin42.After73B.row3_78_104 := rfl
private theorem signedB1_3_52_104 : Spin42.After73B.list1_3_52_104 = Spin42.After73B.row3_52_104 := together signedB1_3_52_78 signedB1_3_78_104
private theorem signedB1_3_0_104 : Spin42.After73B.list1_3_0_104 = Spin42.After73B.row3_0_104 := together signedB1_3_0_52 signedB1_3_52_104
private theorem signedB1_3_104_130 : Spin42.After73B.list1_3_104_130 = Spin42.After73B.row3_104_130 := rfl
private theorem signedB1_3_130_156 : Spin42.After73B.list1_3_130_156 = Spin42.After73B.row3_130_156 := rfl
private theorem signedB1_3_104_156 : Spin42.After73B.list1_3_104_156 = Spin42.After73B.row3_104_156 := together signedB1_3_104_130 signedB1_3_130_156
private theorem signedB1_3_156_182 : Spin42.After73B.list1_3_156_182 = Spin42.After73B.row3_156_182 := rfl
private theorem signedB1_3_182_209 : Spin42.After73B.list1_3_182_209 = Spin42.After73B.row3_182_209 := rfl
private theorem signedB1_3_156_209 : Spin42.After73B.list1_3_156_209 = Spin42.After73B.row3_156_209 := together signedB1_3_156_182 signedB1_3_182_209
private theorem signedB1_3_104_209 : Spin42.After73B.list1_3_104_209 = Spin42.After73B.row3_104_209 := together signedB1_3_104_156 signedB1_3_156_209
private theorem signedB1_3_0_209 : Spin42.After73B.list1_3_0_209 = Spin42.After73B.row3_0_209 := together signedB1_3_0_104 signedB1_3_104_209
private theorem runB1_3_0_209 : Run route1 (trace route1 (zeros core)) core Spin42.After73B.row3_0_209 Spin42.After73B.pay1_3_0_209 := by
  rw [← signedB1_3_0_209]
  exact Spin42.After73B.stamp1_3_0_209
private theorem zB1_3 : spin 1 3 more73 ≡ Spin42.After73B.pay1_3_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis3 Spin42.After73B.fit3_0_209 path1 runB1_3_0_209
theorem pass1 : tested bases73 extra73 more73 1 :=
  pass invoice1 bigp1 tinyp1 z1_0 z1_1 z1_2 z1_3 zB1_0 zB1_1 zB1_2 zB1_3 shape73.frames (asCollection paid_1_0_23 rfl) checked1
#print axioms pass1
private theorem same0_2_0_24 : B0.Side73.cols_2_0_24 = B0.Side73.cols_0_0_24 := rfl
private theorem same0_2_24_49 : B0.Side73.cols_2_24_49 = B0.Side73.cols_0_24_49 := rfl
private theorem same0_2_0_49 : B0.Side73.cols_2_0_49 = B0.Side73.cols_0_0_49 := together same0_2_0_24 same0_2_24_49
private theorem same0_2_49_73 : B0.Side73.cols_2_49_73 = B0.Side73.cols_0_49_73 := rfl
private theorem same0_2_73_98 : B0.Side73.cols_2_73_98 = B0.Side73.cols_0_73_98 := rfl
private theorem same0_2_49_98 : B0.Side73.cols_2_49_98 = B0.Side73.cols_0_49_98 := together same0_2_49_73 same0_2_73_98
private theorem same0_2_0_98 : B0.Side73.cols_2_0_98 = B0.Side73.cols_0_0_98 := together same0_2_0_49 same0_2_49_98
private theorem same0_2_98_122 : B0.Side73.cols_2_98_122 = B0.Side73.cols_0_98_122 := rfl
private theorem same0_2_122_147 : B0.Side73.cols_2_122_147 = B0.Side73.cols_0_122_147 := rfl
private theorem same0_2_98_147 : B0.Side73.cols_2_98_147 = B0.Side73.cols_0_98_147 := together same0_2_98_122 same0_2_122_147
private theorem same0_2_147_172 : B0.Side73.cols_2_147_172 = B0.Side73.cols_0_147_172 := rfl
private theorem same0_2_172_197 : B0.Side73.cols_2_172_197 = B0.Side73.cols_0_172_197 := rfl
private theorem same0_2_147_197 : B0.Side73.cols_2_147_197 = B0.Side73.cols_0_147_197 := together same0_2_147_172 same0_2_172_197
private theorem same0_2_98_197 : B0.Side73.cols_2_98_197 = B0.Side73.cols_0_98_197 := together same0_2_98_147 same0_2_147_197
private theorem same0_2_0_197 : B0.Side73.cols_2_0_197 = B0.Side73.cols_0_0_197 := together same0_2_0_98 same0_2_98_197
private theorem same0_2_197_221 : B0.Side73.cols_2_197_221 = B0.Side73.cols_0_197_221 := rfl
private theorem same0_2_221_246 : B0.Side73.cols_2_221_246 = B0.Side73.cols_0_221_246 := rfl
private theorem same0_2_197_246 : B0.Side73.cols_2_197_246 = B0.Side73.cols_0_197_246 := together same0_2_197_221 same0_2_221_246
private theorem same0_2_246_271 : B0.Side73.cols_2_246_271 = B0.Side73.cols_0_246_271 := rfl
private theorem same0_2_271_296 : B0.Side73.cols_2_271_296 = B0.Side73.cols_0_271_296 := rfl
private theorem same0_2_246_296 : B0.Side73.cols_2_246_296 = B0.Side73.cols_0_246_296 := together same0_2_246_271 same0_2_271_296
private theorem same0_2_197_296 : B0.Side73.cols_2_197_296 = B0.Side73.cols_0_197_296 := together same0_2_197_246 same0_2_246_296
private theorem same0_2_296_320 : B0.Side73.cols_2_296_320 = B0.Side73.cols_0_296_320 := rfl
private theorem same0_2_320_345 : B0.Side73.cols_2_320_345 = B0.Side73.cols_0_320_345 := rfl
private theorem same0_2_296_345 : B0.Side73.cols_2_296_345 = B0.Side73.cols_0_296_345 := together same0_2_296_320 same0_2_320_345
private theorem same0_2_345_370 : B0.Side73.cols_2_345_370 = B0.Side73.cols_0_345_370 := rfl
private theorem same0_2_370_395 : B0.Side73.cols_2_370_395 = B0.Side73.cols_0_370_395 := rfl
private theorem same0_2_345_395 : B0.Side73.cols_2_345_395 = B0.Side73.cols_0_345_395 := together same0_2_345_370 same0_2_370_395
private theorem same0_2_296_395 : B0.Side73.cols_2_296_395 = B0.Side73.cols_0_296_395 := together same0_2_296_345 same0_2_345_395
private theorem same0_2_197_395 : B0.Side73.cols_2_197_395 = B0.Side73.cols_0_197_395 := together same0_2_197_296 same0_2_296_395
private theorem same0_2_0_395 : B0.Side73.cols_2_0_395 = B0.Side73.cols_0_0_395 := together same0_2_0_197 same0_2_197_395
private theorem g0p2 : Share 2 false (B0.Side73.cols_0_0_395.map (bar B0.base)) B0.Side73.mass_2_0_395 := by
  rw [← same0_2_0_395]
  exact share B0.ok B0.pass2 B0.Side73.proved_2_0_395
private theorem same1_2_0_24 : B1.Side73.cols_2_0_24 = B1.Side73.cols_0_0_24 := rfl
private theorem same1_2_24_48 : B1.Side73.cols_2_24_48 = B1.Side73.cols_0_24_48 := rfl
private theorem same1_2_0_48 : B1.Side73.cols_2_0_48 = B1.Side73.cols_0_0_48 := together same1_2_0_24 same1_2_24_48
private theorem same1_2_48_72 : B1.Side73.cols_2_48_72 = B1.Side73.cols_0_48_72 := rfl
private theorem same1_2_72_96 : B1.Side73.cols_2_72_96 = B1.Side73.cols_0_72_96 := rfl
private theorem same1_2_48_96 : B1.Side73.cols_2_48_96 = B1.Side73.cols_0_48_96 := together same1_2_48_72 same1_2_72_96
private theorem same1_2_0_96 : B1.Side73.cols_2_0_96 = B1.Side73.cols_0_0_96 := together same1_2_0_48 same1_2_48_96
private theorem same1_2_96_120 : B1.Side73.cols_2_96_120 = B1.Side73.cols_0_96_120 := rfl
private theorem same1_2_120_144 : B1.Side73.cols_2_120_144 = B1.Side73.cols_0_120_144 := rfl
private theorem same1_2_96_144 : B1.Side73.cols_2_96_144 = B1.Side73.cols_0_96_144 := together same1_2_96_120 same1_2_120_144
private theorem same1_2_144_168 : B1.Side73.cols_2_144_168 = B1.Side73.cols_0_144_168 := rfl
private theorem same1_2_168_192 : B1.Side73.cols_2_168_192 = B1.Side73.cols_0_168_192 := rfl
private theorem same1_2_144_192 : B1.Side73.cols_2_144_192 = B1.Side73.cols_0_144_192 := together same1_2_144_168 same1_2_168_192
private theorem same1_2_96_192 : B1.Side73.cols_2_96_192 = B1.Side73.cols_0_96_192 := together same1_2_96_144 same1_2_144_192
private theorem same1_2_0_192 : B1.Side73.cols_2_0_192 = B1.Side73.cols_0_0_192 := together same1_2_0_96 same1_2_96_192
private theorem same1_2_192_216 : B1.Side73.cols_2_192_216 = B1.Side73.cols_0_192_216 := rfl
private theorem same1_2_216_240 : B1.Side73.cols_2_216_240 = B1.Side73.cols_0_216_240 := rfl
private theorem same1_2_192_240 : B1.Side73.cols_2_192_240 = B1.Side73.cols_0_192_240 := together same1_2_192_216 same1_2_216_240
private theorem same1_2_240_264 : B1.Side73.cols_2_240_264 = B1.Side73.cols_0_240_264 := rfl
private theorem same1_2_264_288 : B1.Side73.cols_2_264_288 = B1.Side73.cols_0_264_288 := rfl
private theorem same1_2_240_288 : B1.Side73.cols_2_240_288 = B1.Side73.cols_0_240_288 := together same1_2_240_264 same1_2_264_288
private theorem same1_2_192_288 : B1.Side73.cols_2_192_288 = B1.Side73.cols_0_192_288 := together same1_2_192_240 same1_2_240_288
private theorem same1_2_288_312 : B1.Side73.cols_2_288_312 = B1.Side73.cols_0_288_312 := rfl
private theorem same1_2_312_336 : B1.Side73.cols_2_312_336 = B1.Side73.cols_0_312_336 := rfl
private theorem same1_2_288_336 : B1.Side73.cols_2_288_336 = B1.Side73.cols_0_288_336 := together same1_2_288_312 same1_2_312_336
private theorem same1_2_336_360 : B1.Side73.cols_2_336_360 = B1.Side73.cols_0_336_360 := rfl
private theorem same1_2_360_385 : B1.Side73.cols_2_360_385 = B1.Side73.cols_0_360_385 := rfl
private theorem same1_2_336_385 : B1.Side73.cols_2_336_385 = B1.Side73.cols_0_336_385 := together same1_2_336_360 same1_2_360_385
private theorem same1_2_288_385 : B1.Side73.cols_2_288_385 = B1.Side73.cols_0_288_385 := together same1_2_288_336 same1_2_336_385
private theorem same1_2_192_385 : B1.Side73.cols_2_192_385 = B1.Side73.cols_0_192_385 := together same1_2_192_288 same1_2_288_385
private theorem same1_2_0_385 : B1.Side73.cols_2_0_385 = B1.Side73.cols_0_0_385 := together same1_2_0_192 same1_2_192_385
private theorem g1p2 : Share 2 false (B1.Side73.cols_0_0_385.map (bar B1.base)) B1.Side73.mass_2_0_385 := by
  rw [← same1_2_0_385]
  exact share B1.ok B1.pass2 B1.Side73.proved_2_0_385
private theorem same2_2_0_24 : B2.Side73.cols_2_0_24 = B2.Side73.cols_0_0_24 := rfl
private theorem same2_2_24_48 : B2.Side73.cols_2_24_48 = B2.Side73.cols_0_24_48 := rfl
private theorem same2_2_0_48 : B2.Side73.cols_2_0_48 = B2.Side73.cols_0_0_48 := together same2_2_0_24 same2_2_24_48
private theorem same2_2_48_72 : B2.Side73.cols_2_48_72 = B2.Side73.cols_0_48_72 := rfl
private theorem same2_2_72_96 : B2.Side73.cols_2_72_96 = B2.Side73.cols_0_72_96 := rfl
private theorem same2_2_48_96 : B2.Side73.cols_2_48_96 = B2.Side73.cols_0_48_96 := together same2_2_48_72 same2_2_72_96
private theorem same2_2_0_96 : B2.Side73.cols_2_0_96 = B2.Side73.cols_0_0_96 := together same2_2_0_48 same2_2_48_96
private theorem same2_2_96_120 : B2.Side73.cols_2_96_120 = B2.Side73.cols_0_96_120 := rfl
private theorem same2_2_120_144 : B2.Side73.cols_2_120_144 = B2.Side73.cols_0_120_144 := rfl
private theorem same2_2_96_144 : B2.Side73.cols_2_96_144 = B2.Side73.cols_0_96_144 := together same2_2_96_120 same2_2_120_144
private theorem same2_2_144_168 : B2.Side73.cols_2_144_168 = B2.Side73.cols_0_144_168 := rfl
private theorem same2_2_168_192 : B2.Side73.cols_2_168_192 = B2.Side73.cols_0_168_192 := rfl
private theorem same2_2_144_192 : B2.Side73.cols_2_144_192 = B2.Side73.cols_0_144_192 := together same2_2_144_168 same2_2_168_192
private theorem same2_2_96_192 : B2.Side73.cols_2_96_192 = B2.Side73.cols_0_96_192 := together same2_2_96_144 same2_2_144_192
private theorem same2_2_0_192 : B2.Side73.cols_2_0_192 = B2.Side73.cols_0_0_192 := together same2_2_0_96 same2_2_96_192
private theorem same2_2_192_216 : B2.Side73.cols_2_192_216 = B2.Side73.cols_0_192_216 := rfl
private theorem same2_2_216_240 : B2.Side73.cols_2_216_240 = B2.Side73.cols_0_216_240 := rfl
private theorem same2_2_192_240 : B2.Side73.cols_2_192_240 = B2.Side73.cols_0_192_240 := together same2_2_192_216 same2_2_216_240
private theorem same2_2_240_264 : B2.Side73.cols_2_240_264 = B2.Side73.cols_0_240_264 := rfl
private theorem same2_2_264_288 : B2.Side73.cols_2_264_288 = B2.Side73.cols_0_264_288 := rfl
private theorem same2_2_240_288 : B2.Side73.cols_2_240_288 = B2.Side73.cols_0_240_288 := together same2_2_240_264 same2_2_264_288
private theorem same2_2_192_288 : B2.Side73.cols_2_192_288 = B2.Side73.cols_0_192_288 := together same2_2_192_240 same2_2_240_288
private theorem same2_2_288_312 : B2.Side73.cols_2_288_312 = B2.Side73.cols_0_288_312 := rfl
private theorem same2_2_312_336 : B2.Side73.cols_2_312_336 = B2.Side73.cols_0_312_336 := rfl
private theorem same2_2_288_336 : B2.Side73.cols_2_288_336 = B2.Side73.cols_0_288_336 := together same2_2_288_312 same2_2_312_336
private theorem same2_2_336_360 : B2.Side73.cols_2_336_360 = B2.Side73.cols_0_336_360 := rfl
private theorem same2_2_360_385 : B2.Side73.cols_2_360_385 = B2.Side73.cols_0_360_385 := rfl
private theorem same2_2_336_385 : B2.Side73.cols_2_336_385 = B2.Side73.cols_0_336_385 := together same2_2_336_360 same2_2_360_385
private theorem same2_2_288_385 : B2.Side73.cols_2_288_385 = B2.Side73.cols_0_288_385 := together same2_2_288_336 same2_2_336_385
private theorem same2_2_192_385 : B2.Side73.cols_2_192_385 = B2.Side73.cols_0_192_385 := together same2_2_192_288 same2_2_288_385
private theorem same2_2_0_385 : B2.Side73.cols_2_0_385 = B2.Side73.cols_0_0_385 := together same2_2_0_192 same2_2_192_385
private theorem g2p2 : Share 2 false (B2.Side73.cols_0_0_385.map (bar B2.base)) B2.Side73.mass_2_0_385 := by
  rw [← same2_2_0_385]
  exact share B2.ok B2.pass2 B2.Side73.proved_2_0_385
private theorem same3_2_0_23 : B3.Side73.cols_2_0_23 = B3.Side73.cols_0_0_23 := rfl
private theorem same3_2_23_46 : B3.Side73.cols_2_23_46 = B3.Side73.cols_0_23_46 := rfl
private theorem same3_2_0_46 : B3.Side73.cols_2_0_46 = B3.Side73.cols_0_0_46 := together same3_2_0_23 same3_2_23_46
private theorem same3_2_46_69 : B3.Side73.cols_2_46_69 = B3.Side73.cols_0_46_69 := rfl
private theorem same3_2_69_93 : B3.Side73.cols_2_69_93 = B3.Side73.cols_0_69_93 := rfl
private theorem same3_2_46_93 : B3.Side73.cols_2_46_93 = B3.Side73.cols_0_46_93 := together same3_2_46_69 same3_2_69_93
private theorem same3_2_0_93 : B3.Side73.cols_2_0_93 = B3.Side73.cols_0_0_93 := together same3_2_0_46 same3_2_46_93
private theorem same3_2_93_116 : B3.Side73.cols_2_93_116 = B3.Side73.cols_0_93_116 := rfl
private theorem same3_2_116_140 : B3.Side73.cols_2_116_140 = B3.Side73.cols_0_116_140 := rfl
private theorem same3_2_93_140 : B3.Side73.cols_2_93_140 = B3.Side73.cols_0_93_140 := together same3_2_93_116 same3_2_116_140
private theorem same3_2_140_163 : B3.Side73.cols_2_140_163 = B3.Side73.cols_0_140_163 := rfl
private theorem same3_2_163_187 : B3.Side73.cols_2_163_187 = B3.Side73.cols_0_163_187 := rfl
private theorem same3_2_140_187 : B3.Side73.cols_2_140_187 = B3.Side73.cols_0_140_187 := together same3_2_140_163 same3_2_163_187
private theorem same3_2_93_187 : B3.Side73.cols_2_93_187 = B3.Side73.cols_0_93_187 := together same3_2_93_140 same3_2_140_187
private theorem same3_2_0_187 : B3.Side73.cols_2_0_187 = B3.Side73.cols_0_0_187 := together same3_2_0_93 same3_2_93_187
private theorem same3_2_187_210 : B3.Side73.cols_2_187_210 = B3.Side73.cols_0_187_210 := rfl
private theorem same3_2_210_233 : B3.Side73.cols_2_210_233 = B3.Side73.cols_0_210_233 := rfl
private theorem same3_2_187_233 : B3.Side73.cols_2_187_233 = B3.Side73.cols_0_187_233 := together same3_2_187_210 same3_2_210_233
private theorem same3_2_233_256 : B3.Side73.cols_2_233_256 = B3.Side73.cols_0_233_256 := rfl
private theorem same3_2_256_280 : B3.Side73.cols_2_256_280 = B3.Side73.cols_0_256_280 := rfl
private theorem same3_2_233_280 : B3.Side73.cols_2_233_280 = B3.Side73.cols_0_233_280 := together same3_2_233_256 same3_2_256_280
private theorem same3_2_187_280 : B3.Side73.cols_2_187_280 = B3.Side73.cols_0_187_280 := together same3_2_187_233 same3_2_233_280
private theorem same3_2_280_303 : B3.Side73.cols_2_280_303 = B3.Side73.cols_0_280_303 := rfl
private theorem same3_2_303_327 : B3.Side73.cols_2_303_327 = B3.Side73.cols_0_303_327 := rfl
private theorem same3_2_280_327 : B3.Side73.cols_2_280_327 = B3.Side73.cols_0_280_327 := together same3_2_280_303 same3_2_303_327
private theorem same3_2_327_350 : B3.Side73.cols_2_327_350 = B3.Side73.cols_0_327_350 := rfl
private theorem same3_2_350_374 : B3.Side73.cols_2_350_374 = B3.Side73.cols_0_350_374 := rfl
private theorem same3_2_327_374 : B3.Side73.cols_2_327_374 = B3.Side73.cols_0_327_374 := together same3_2_327_350 same3_2_350_374
private theorem same3_2_280_374 : B3.Side73.cols_2_280_374 = B3.Side73.cols_0_280_374 := together same3_2_280_327 same3_2_327_374
private theorem same3_2_187_374 : B3.Side73.cols_2_187_374 = B3.Side73.cols_0_187_374 := together same3_2_187_280 same3_2_280_374
private theorem same3_2_0_374 : B3.Side73.cols_2_0_374 = B3.Side73.cols_0_0_374 := together same3_2_0_187 same3_2_187_374
private theorem g3p2 : Share 2 false (B3.Side73.cols_0_0_374.map (bar B3.base)) B3.Side73.mass_2_0_374 := by
  rw [← same3_2_0_374]
  exact share B3.ok B3.pass2 B3.Side73.proved_2_0_374
private theorem same4_2_0_30 : B4.Side73.cols_2_0_30 = B4.Side73.cols_0_0_30 := rfl
private theorem same4_2_30_60 : B4.Side73.cols_2_30_60 = B4.Side73.cols_0_30_60 := rfl
private theorem same4_2_0_60 : B4.Side73.cols_2_0_60 = B4.Side73.cols_0_0_60 := together same4_2_0_30 same4_2_30_60
private theorem g4p2 : Share 2 true (B4.Side73.cols_0_0_60.map (bar B4.base)) B4.Side73.mass_2_0_60 := by
  rw [← same4_2_0_60]
  exact share B4.ok B4.pass2 B4.Side73.proved_2_0_60
private theorem same5_2_0_25 : B5.Side73.cols_2_0_25 = B5.Side73.cols_0_0_25 := rfl
private theorem same5_2_25_50 : B5.Side73.cols_2_25_50 = B5.Side73.cols_0_25_50 := rfl
private theorem same5_2_0_50 : B5.Side73.cols_2_0_50 = B5.Side73.cols_0_0_50 := together same5_2_0_25 same5_2_25_50
private theorem g5p2 : Share 2 true (B5.Side73.cols_0_0_50.map (bar B5.base)) B5.Side73.mass_2_0_50 := by
  rw [← same5_2_0_50]
  exact share B5.ok B5.pass2 B5.Side73.proved_2_0_50
private theorem same6_2_0_25 : B6.Side73.cols_2_0_25 = B6.Side73.cols_0_0_25 := rfl
private theorem same6_2_25_50 : B6.Side73.cols_2_25_50 = B6.Side73.cols_0_25_50 := rfl
private theorem same6_2_0_50 : B6.Side73.cols_2_0_50 = B6.Side73.cols_0_0_50 := together same6_2_0_25 same6_2_25_50
private theorem g6p2 : Share 2 true (B6.Side73.cols_0_0_50.map (bar B6.base)) B6.Side73.mass_2_0_50 := by
  rw [← same6_2_0_50]
  exact share B6.ok B6.pass2 B6.Side73.proved_2_0_50
private theorem same7_2_0_24 : B7.Side73.cols_2_0_24 = B7.Side73.cols_0_0_24 := rfl
private theorem same7_2_24_49 : B7.Side73.cols_2_24_49 = B7.Side73.cols_0_24_49 := rfl
private theorem same7_2_0_49 : B7.Side73.cols_2_0_49 = B7.Side73.cols_0_0_49 := together same7_2_0_24 same7_2_24_49
private theorem g7p2 : Share 2 true (B7.Side73.cols_0_0_49.map (bar B7.base)) B7.Side73.mass_2_0_49 := by
  rw [← same7_2_0_49]
  exact share B7.ok B7.pass2 B7.Side73.proved_2_0_49
private theorem bigp2 : Share 2 false big73 (close4 B0.Side73.mass_2_0_395 B1.Side73.mass_2_0_385 B2.Side73.mass_2_0_385 B3.Side73.mass_2_0_374) :=
  assemble4 g0p2 g1p2 g2p2 g3p2
private theorem tinyp2 : Share 2 true tiny73 (close4 B4.Side73.mass_2_0_60 B5.Side73.mass_2_0_50 B6.Side73.mass_2_0_50 B7.Side73.mass_2_0_49) :=
  assemble4 g4p2 g5p2 g6p2 g7p2
private theorem signed2_0_0_26 : list2_0_0_26 = row0_0_26 := rfl
private theorem signed2_0_26_52 : list2_0_26_52 = row0_26_52 := rfl
private theorem signed2_0_0_52 : list2_0_0_52 = row0_0_52 := together signed2_0_0_26 signed2_0_26_52
private theorem signed2_0_52_78 : list2_0_52_78 = row0_52_78 := rfl
private theorem signed2_0_78_104 : list2_0_78_104 = row0_78_104 := rfl
private theorem signed2_0_52_104 : list2_0_52_104 = row0_52_104 := together signed2_0_52_78 signed2_0_78_104
private theorem signed2_0_0_104 : list2_0_0_104 = row0_0_104 := together signed2_0_0_52 signed2_0_52_104
private theorem signed2_0_104_130 : list2_0_104_130 = row0_104_130 := rfl
private theorem signed2_0_130_156 : list2_0_130_156 = row0_130_156 := rfl
private theorem signed2_0_104_156 : list2_0_104_156 = row0_104_156 := together signed2_0_104_130 signed2_0_130_156
private theorem signed2_0_156_182 : list2_0_156_182 = row0_156_182 := rfl
private theorem signed2_0_182_209 : list2_0_182_209 = row0_182_209 := rfl
private theorem signed2_0_156_209 : list2_0_156_209 = row0_156_209 := together signed2_0_156_182 signed2_0_182_209
private theorem signed2_0_104_209 : list2_0_104_209 = row0_104_209 := together signed2_0_104_156 signed2_0_156_209
private theorem signed2_0_0_209 : list2_0_0_209 = row0_0_209 := together signed2_0_0_104 signed2_0_104_209
private theorem run2_0_0_209 : Run route2 (trace route2 (zeros core)) core row0_0_209 pay2_0_0_209 := by
  rw [← signed2_0_0_209]
  exact stamp2_0_0_209
private theorem z2_0 : spin 2 0 extra73 ≡ pay2_0_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis0 fit0_0_209 path2 run2_0_0_209
private theorem signed2_1_0_26 : list2_1_0_26 = row1_0_26 := rfl
private theorem signed2_1_26_52 : list2_1_26_52 = row1_26_52 := rfl
private theorem signed2_1_0_52 : list2_1_0_52 = row1_0_52 := together signed2_1_0_26 signed2_1_26_52
private theorem signed2_1_52_78 : list2_1_52_78 = row1_52_78 := rfl
private theorem signed2_1_78_104 : list2_1_78_104 = row1_78_104 := rfl
private theorem signed2_1_52_104 : list2_1_52_104 = row1_52_104 := together signed2_1_52_78 signed2_1_78_104
private theorem signed2_1_0_104 : list2_1_0_104 = row1_0_104 := together signed2_1_0_52 signed2_1_52_104
private theorem signed2_1_104_130 : list2_1_104_130 = row1_104_130 := rfl
private theorem signed2_1_130_156 : list2_1_130_156 = row1_130_156 := rfl
private theorem signed2_1_104_156 : list2_1_104_156 = row1_104_156 := together signed2_1_104_130 signed2_1_130_156
private theorem signed2_1_156_182 : list2_1_156_182 = row1_156_182 := rfl
private theorem signed2_1_182_209 : list2_1_182_209 = row1_182_209 := rfl
private theorem signed2_1_156_209 : list2_1_156_209 = row1_156_209 := together signed2_1_156_182 signed2_1_182_209
private theorem signed2_1_104_209 : list2_1_104_209 = row1_104_209 := together signed2_1_104_156 signed2_1_156_209
private theorem signed2_1_0_209 : list2_1_0_209 = row1_0_209 := together signed2_1_0_104 signed2_1_104_209
private theorem run2_1_0_209 : Run route2 (trace route2 (zeros core)) core row1_0_209 pay2_1_0_209 := by
  rw [← signed2_1_0_209]
  exact stamp2_1_0_209
private theorem z2_1 : spin 2 1 extra73 ≡ pay2_1_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis1 fit1_0_209 path2 run2_1_0_209
private theorem signed2_2_0_26 : list2_2_0_26 = row2_0_26 := rfl
private theorem signed2_2_26_52 : list2_2_26_52 = row2_26_52 := rfl
private theorem signed2_2_0_52 : list2_2_0_52 = row2_0_52 := together signed2_2_0_26 signed2_2_26_52
private theorem signed2_2_52_78 : list2_2_52_78 = row2_52_78 := rfl
private theorem signed2_2_78_104 : list2_2_78_104 = row2_78_104 := rfl
private theorem signed2_2_52_104 : list2_2_52_104 = row2_52_104 := together signed2_2_52_78 signed2_2_78_104
private theorem signed2_2_0_104 : list2_2_0_104 = row2_0_104 := together signed2_2_0_52 signed2_2_52_104
private theorem signed2_2_104_130 : list2_2_104_130 = row2_104_130 := rfl
private theorem signed2_2_130_156 : list2_2_130_156 = row2_130_156 := rfl
private theorem signed2_2_104_156 : list2_2_104_156 = row2_104_156 := together signed2_2_104_130 signed2_2_130_156
private theorem signed2_2_156_182 : list2_2_156_182 = row2_156_182 := rfl
private theorem signed2_2_182_209 : list2_2_182_209 = row2_182_209 := rfl
private theorem signed2_2_156_209 : list2_2_156_209 = row2_156_209 := together signed2_2_156_182 signed2_2_182_209
private theorem signed2_2_104_209 : list2_2_104_209 = row2_104_209 := together signed2_2_104_156 signed2_2_156_209
private theorem signed2_2_0_209 : list2_2_0_209 = row2_0_209 := together signed2_2_0_104 signed2_2_104_209
private theorem run2_2_0_209 : Run route2 (trace route2 (zeros core)) core row2_0_209 pay2_2_0_209 := by
  rw [← signed2_2_0_209]
  exact stamp2_2_0_209
private theorem z2_2 : spin 2 2 extra73 ≡ pay2_2_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis2 fit2_0_209 path2 run2_2_0_209
private theorem signed2_3_0_26 : list2_3_0_26 = row3_0_26 := rfl
private theorem signed2_3_26_52 : list2_3_26_52 = row3_26_52 := rfl
private theorem signed2_3_0_52 : list2_3_0_52 = row3_0_52 := together signed2_3_0_26 signed2_3_26_52
private theorem signed2_3_52_78 : list2_3_52_78 = row3_52_78 := rfl
private theorem signed2_3_78_104 : list2_3_78_104 = row3_78_104 := rfl
private theorem signed2_3_52_104 : list2_3_52_104 = row3_52_104 := together signed2_3_52_78 signed2_3_78_104
private theorem signed2_3_0_104 : list2_3_0_104 = row3_0_104 := together signed2_3_0_52 signed2_3_52_104
private theorem signed2_3_104_130 : list2_3_104_130 = row3_104_130 := rfl
private theorem signed2_3_130_156 : list2_3_130_156 = row3_130_156 := rfl
private theorem signed2_3_104_156 : list2_3_104_156 = row3_104_156 := together signed2_3_104_130 signed2_3_130_156
private theorem signed2_3_156_182 : list2_3_156_182 = row3_156_182 := rfl
private theorem signed2_3_182_209 : list2_3_182_209 = row3_182_209 := rfl
private theorem signed2_3_156_209 : list2_3_156_209 = row3_156_209 := together signed2_3_156_182 signed2_3_182_209
private theorem signed2_3_104_209 : list2_3_104_209 = row3_104_209 := together signed2_3_104_156 signed2_3_156_209
private theorem signed2_3_0_209 : list2_3_0_209 = row3_0_209 := together signed2_3_0_104 signed2_3_104_209
private theorem run2_3_0_209 : Run route2 (trace route2 (zeros core)) core row3_0_209 pay2_3_0_209 := by
  rw [← signed2_3_0_209]
  exact stamp2_3_0_209
private theorem z2_3 : spin 2 3 extra73 ≡ pay2_3_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis3 fit3_0_209 path2 run2_3_0_209
private theorem signedB2_0_0_26 : Spin42.After73B.list2_0_0_26 = Spin42.After73B.row0_0_26 := rfl
private theorem signedB2_0_26_52 : Spin42.After73B.list2_0_26_52 = Spin42.After73B.row0_26_52 := rfl
private theorem signedB2_0_0_52 : Spin42.After73B.list2_0_0_52 = Spin42.After73B.row0_0_52 := together signedB2_0_0_26 signedB2_0_26_52
private theorem signedB2_0_52_78 : Spin42.After73B.list2_0_52_78 = Spin42.After73B.row0_52_78 := rfl
private theorem signedB2_0_78_104 : Spin42.After73B.list2_0_78_104 = Spin42.After73B.row0_78_104 := rfl
private theorem signedB2_0_52_104 : Spin42.After73B.list2_0_52_104 = Spin42.After73B.row0_52_104 := together signedB2_0_52_78 signedB2_0_78_104
private theorem signedB2_0_0_104 : Spin42.After73B.list2_0_0_104 = Spin42.After73B.row0_0_104 := together signedB2_0_0_52 signedB2_0_52_104
private theorem signedB2_0_104_130 : Spin42.After73B.list2_0_104_130 = Spin42.After73B.row0_104_130 := rfl
private theorem signedB2_0_130_156 : Spin42.After73B.list2_0_130_156 = Spin42.After73B.row0_130_156 := rfl
private theorem signedB2_0_104_156 : Spin42.After73B.list2_0_104_156 = Spin42.After73B.row0_104_156 := together signedB2_0_104_130 signedB2_0_130_156
private theorem signedB2_0_156_182 : Spin42.After73B.list2_0_156_182 = Spin42.After73B.row0_156_182 := rfl
private theorem signedB2_0_182_209 : Spin42.After73B.list2_0_182_209 = Spin42.After73B.row0_182_209 := rfl
private theorem signedB2_0_156_209 : Spin42.After73B.list2_0_156_209 = Spin42.After73B.row0_156_209 := together signedB2_0_156_182 signedB2_0_182_209
private theorem signedB2_0_104_209 : Spin42.After73B.list2_0_104_209 = Spin42.After73B.row0_104_209 := together signedB2_0_104_156 signedB2_0_156_209
private theorem signedB2_0_0_209 : Spin42.After73B.list2_0_0_209 = Spin42.After73B.row0_0_209 := together signedB2_0_0_104 signedB2_0_104_209
private theorem runB2_0_0_209 : Run route2 (trace route2 (zeros core)) core Spin42.After73B.row0_0_209 Spin42.After73B.pay2_0_0_209 := by
  rw [← signedB2_0_0_209]
  exact Spin42.After73B.stamp2_0_0_209
private theorem zB2_0 : spin 2 0 more73 ≡ Spin42.After73B.pay2_0_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis0 Spin42.After73B.fit0_0_209 path2 runB2_0_0_209
private theorem signedB2_1_0_26 : Spin42.After73B.list2_1_0_26 = Spin42.After73B.row1_0_26 := rfl
private theorem signedB2_1_26_52 : Spin42.After73B.list2_1_26_52 = Spin42.After73B.row1_26_52 := rfl
private theorem signedB2_1_0_52 : Spin42.After73B.list2_1_0_52 = Spin42.After73B.row1_0_52 := together signedB2_1_0_26 signedB2_1_26_52
private theorem signedB2_1_52_78 : Spin42.After73B.list2_1_52_78 = Spin42.After73B.row1_52_78 := rfl
private theorem signedB2_1_78_104 : Spin42.After73B.list2_1_78_104 = Spin42.After73B.row1_78_104 := rfl
private theorem signedB2_1_52_104 : Spin42.After73B.list2_1_52_104 = Spin42.After73B.row1_52_104 := together signedB2_1_52_78 signedB2_1_78_104
private theorem signedB2_1_0_104 : Spin42.After73B.list2_1_0_104 = Spin42.After73B.row1_0_104 := together signedB2_1_0_52 signedB2_1_52_104
private theorem signedB2_1_104_130 : Spin42.After73B.list2_1_104_130 = Spin42.After73B.row1_104_130 := rfl
private theorem signedB2_1_130_156 : Spin42.After73B.list2_1_130_156 = Spin42.After73B.row1_130_156 := rfl
private theorem signedB2_1_104_156 : Spin42.After73B.list2_1_104_156 = Spin42.After73B.row1_104_156 := together signedB2_1_104_130 signedB2_1_130_156
private theorem signedB2_1_156_182 : Spin42.After73B.list2_1_156_182 = Spin42.After73B.row1_156_182 := rfl
private theorem signedB2_1_182_209 : Spin42.After73B.list2_1_182_209 = Spin42.After73B.row1_182_209 := rfl
private theorem signedB2_1_156_209 : Spin42.After73B.list2_1_156_209 = Spin42.After73B.row1_156_209 := together signedB2_1_156_182 signedB2_1_182_209
private theorem signedB2_1_104_209 : Spin42.After73B.list2_1_104_209 = Spin42.After73B.row1_104_209 := together signedB2_1_104_156 signedB2_1_156_209
private theorem signedB2_1_0_209 : Spin42.After73B.list2_1_0_209 = Spin42.After73B.row1_0_209 := together signedB2_1_0_104 signedB2_1_104_209
private theorem runB2_1_0_209 : Run route2 (trace route2 (zeros core)) core Spin42.After73B.row1_0_209 Spin42.After73B.pay2_1_0_209 := by
  rw [← signedB2_1_0_209]
  exact Spin42.After73B.stamp2_1_0_209
private theorem zB2_1 : spin 2 1 more73 ≡ Spin42.After73B.pay2_1_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis1 Spin42.After73B.fit1_0_209 path2 runB2_1_0_209
private theorem signedB2_2_0_26 : Spin42.After73B.list2_2_0_26 = Spin42.After73B.row2_0_26 := rfl
private theorem signedB2_2_26_52 : Spin42.After73B.list2_2_26_52 = Spin42.After73B.row2_26_52 := rfl
private theorem signedB2_2_0_52 : Spin42.After73B.list2_2_0_52 = Spin42.After73B.row2_0_52 := together signedB2_2_0_26 signedB2_2_26_52
private theorem signedB2_2_52_78 : Spin42.After73B.list2_2_52_78 = Spin42.After73B.row2_52_78 := rfl
private theorem signedB2_2_78_104 : Spin42.After73B.list2_2_78_104 = Spin42.After73B.row2_78_104 := rfl
private theorem signedB2_2_52_104 : Spin42.After73B.list2_2_52_104 = Spin42.After73B.row2_52_104 := together signedB2_2_52_78 signedB2_2_78_104
private theorem signedB2_2_0_104 : Spin42.After73B.list2_2_0_104 = Spin42.After73B.row2_0_104 := together signedB2_2_0_52 signedB2_2_52_104
private theorem signedB2_2_104_130 : Spin42.After73B.list2_2_104_130 = Spin42.After73B.row2_104_130 := rfl
private theorem signedB2_2_130_156 : Spin42.After73B.list2_2_130_156 = Spin42.After73B.row2_130_156 := rfl
private theorem signedB2_2_104_156 : Spin42.After73B.list2_2_104_156 = Spin42.After73B.row2_104_156 := together signedB2_2_104_130 signedB2_2_130_156
private theorem signedB2_2_156_182 : Spin42.After73B.list2_2_156_182 = Spin42.After73B.row2_156_182 := rfl
private theorem signedB2_2_182_209 : Spin42.After73B.list2_2_182_209 = Spin42.After73B.row2_182_209 := rfl
private theorem signedB2_2_156_209 : Spin42.After73B.list2_2_156_209 = Spin42.After73B.row2_156_209 := together signedB2_2_156_182 signedB2_2_182_209
private theorem signedB2_2_104_209 : Spin42.After73B.list2_2_104_209 = Spin42.After73B.row2_104_209 := together signedB2_2_104_156 signedB2_2_156_209
private theorem signedB2_2_0_209 : Spin42.After73B.list2_2_0_209 = Spin42.After73B.row2_0_209 := together signedB2_2_0_104 signedB2_2_104_209
private theorem runB2_2_0_209 : Run route2 (trace route2 (zeros core)) core Spin42.After73B.row2_0_209 Spin42.After73B.pay2_2_0_209 := by
  rw [← signedB2_2_0_209]
  exact Spin42.After73B.stamp2_2_0_209
private theorem zB2_2 : spin 2 2 more73 ≡ Spin42.After73B.pay2_2_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis2 Spin42.After73B.fit2_0_209 path2 runB2_2_0_209
private theorem signedB2_3_0_26 : Spin42.After73B.list2_3_0_26 = Spin42.After73B.row3_0_26 := rfl
private theorem signedB2_3_26_52 : Spin42.After73B.list2_3_26_52 = Spin42.After73B.row3_26_52 := rfl
private theorem signedB2_3_0_52 : Spin42.After73B.list2_3_0_52 = Spin42.After73B.row3_0_52 := together signedB2_3_0_26 signedB2_3_26_52
private theorem signedB2_3_52_78 : Spin42.After73B.list2_3_52_78 = Spin42.After73B.row3_52_78 := rfl
private theorem signedB2_3_78_104 : Spin42.After73B.list2_3_78_104 = Spin42.After73B.row3_78_104 := rfl
private theorem signedB2_3_52_104 : Spin42.After73B.list2_3_52_104 = Spin42.After73B.row3_52_104 := together signedB2_3_52_78 signedB2_3_78_104
private theorem signedB2_3_0_104 : Spin42.After73B.list2_3_0_104 = Spin42.After73B.row3_0_104 := together signedB2_3_0_52 signedB2_3_52_104
private theorem signedB2_3_104_130 : Spin42.After73B.list2_3_104_130 = Spin42.After73B.row3_104_130 := rfl
private theorem signedB2_3_130_156 : Spin42.After73B.list2_3_130_156 = Spin42.After73B.row3_130_156 := rfl
private theorem signedB2_3_104_156 : Spin42.After73B.list2_3_104_156 = Spin42.After73B.row3_104_156 := together signedB2_3_104_130 signedB2_3_130_156
private theorem signedB2_3_156_182 : Spin42.After73B.list2_3_156_182 = Spin42.After73B.row3_156_182 := rfl
private theorem signedB2_3_182_209 : Spin42.After73B.list2_3_182_209 = Spin42.After73B.row3_182_209 := rfl
private theorem signedB2_3_156_209 : Spin42.After73B.list2_3_156_209 = Spin42.After73B.row3_156_209 := together signedB2_3_156_182 signedB2_3_182_209
private theorem signedB2_3_104_209 : Spin42.After73B.list2_3_104_209 = Spin42.After73B.row3_104_209 := together signedB2_3_104_156 signedB2_3_156_209
private theorem signedB2_3_0_209 : Spin42.After73B.list2_3_0_209 = Spin42.After73B.row3_0_209 := together signedB2_3_0_104 signedB2_3_104_209
private theorem runB2_3_0_209 : Run route2 (trace route2 (zeros core)) core Spin42.After73B.row3_0_209 Spin42.After73B.pay2_3_0_209 := by
  rw [← signedB2_3_0_209]
  exact Spin42.After73B.stamp2_3_0_209
private theorem zB2_3 : spin 2 3 more73 ≡ Spin42.After73B.pay2_3_0_209 [ZMOD Fold.modulus] :=
  Spin42.pay axis3 Spin42.After73B.fit3_0_209 path2 runB2_3_0_209
theorem pass2 : tested bases73 extra73 more73 2 :=
  pass invoice2 bigp2 tinyp2 z2_0 z2_1 z2_2 z2_3 zB2_0 zB2_1 zB2_2 zB2_3 shape73.frames (asCollection paid_2_0_23 rfl) checked2
#print axioms pass2
theorem ready73 : Goal73 := by
  apply harvest73 shape73
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
#print axioms ready73
end
end Thomson.Prism.Route.Cash73
