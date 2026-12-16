import CapCeil.CapW2Data
import CapCeil.CapWFast
import CapCeil.CapHighDefs

/-! # Covering radius w2: pure-kernel scheme, support & polynomial checks (`decide +kernel`) -/

namespace Thomson.CapW2
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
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
  D := by decide +kernel
  hm := by decide +kernel
  mA := by decide +kernel
  cst3 := by decide +kernel
  cst4 := by decide +kernel
  pos := by decide +kernel
  keys := sc3_keys_of_le sc (by decide)

theorem cst0 : cstOK2 sc 0 (6122167 / 10000000 : ℚ) (3078309 / 5000000 : ℚ) := by decide +kernel
theorem cst1 : cstOK2 sc 1 (-1) (3078309 / 5000000 : ℚ) := by decide +kernel
theorem cst2 : cstOK2 sc 2 (-1) (283449 / 500000 : ℚ) := by decide +kernel
theorem cst3 : cstOK2 sc 3 (-1) (283449 / 500000 : ℚ) := by decide +kernel
theorem cst4 : cstOK2 sc 4 (-1) (283449 / 500000 : ℚ) := by decide +kernel
theorem hr2 : (0 : ℚ) < (sc.cst 2).2.1 := by decide +kernel
theorem hc2_eq : (sc.cst 2).1 = cM := by decide +kernel
theorem hr2_eq : (sc.cst 2).2.1 = rM := by decide +kernel
theorem lim1 : (1 : ℚ) ≤ limT := by decide +kernel
theorem hw_box : ∀ g < 5, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
    1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT := by decide +kernel
theorem claim_eq : cert.claim = 811975228303 / 20000000000 := by decide +kernel
theorem wA_ok : ∀ l < 12, ∀ m < l + 1, 0 ≤ Thomson.CapHigh.wA l m := by
  intro l _ m _; unfold Thomson.CapHigh.wA; split_ifs <;> positivity

def S_W : List ℤ := [0x1, 0x1, 0x1, 0x2, 0x2, 0x2, 0xad78ebc5ac6200000, 0x56bc75e2d63100000, 0x2b5e3af16b1880000, 0x6f05b59d3b20000, 0x1312d00, 0x1, 0x1, 0x1, 0x1, 0xb5e620f48000, 0xa56fa5b99019a5c8000000, 0x295be96e64066972000000, 0xf4240, 0x2d79883d20000, 0x1027e72f1f1281308800000000, 0x5bd5e313828182d6f8a51ecf20000000000000, 0x20a063c4a07b5127effe3c439ea248690800000000000000000, 0xb975d6b6ee39e436b3e2fd538e122b44e083ca8120000000000000000000000, 0x41e384470d55b2edbc9333e36d3cf07d0430e9f71168e6298800000000000000000000000000, 0x17688bb5394c2503e5514dc8b5d1db92f385d4a5409f92cfb1f699d5320000000000000000000000000000000, 0xb5e620f48000, 0x1027e72f1f128130880000000, 0x16f578c4e0a060b5be2947b3c800000000000, 0x20a063c4a07b5127effe3c439ea2486908000000000000000, 0x2e5d75adbb8e790dacf8bf54e3848ad13820f2a0480000000000000000000, 0x41e384470d55b2edbc9333e36d3cf07d0430e9f71168e6298800000000000000000000000, 0x5da22ed4e530940f95453722d7476e4bce175295027e4b3ec7da6754c8000000000000000000000000000, 0x16bcc41e90000, 0x813f3978f8940984400000000, 0x2deaf189c140c16b7c528f6790000000000000, 0x105031e2503da893f7ff1e21cf5124348400000000000000000, 0x5cbaeb5b771cf21b59f17ea9c70915a27041e54090000000000000000000000, 0x20f1c22386aad976de4999f1b69e783e821874fb88b47314c400000000000000000000000000, 0xbb445da9ca61281f2a8a6e45ae8edc979c2ea52a04fc967d8fb4cea990000000000000000000000000000000, 0xb5e620f48000, 0x204fce5e3e250261100000000, 0x5bd5e313828182d6f8a51ecf2000000000000, 0x105031e2503da893f7ff1e21cf512434840000000000000000, 0x2e5d75adbb8e790dacf8bf54e3848ad13820f2a04800000000000000000000, 0x83c7088e1aab65db792667c6da79e0fa0861d3ee22d1cc5310000000000000000000000000, 0x17688bb5394c2503e5514dc8b5d1db92f385d4a5409f92cfb1f699d53200000000000000000000000000000, 0x5af3107a4000, 0x813f3978f894098440000000, 0xb7abc627050305adf14a3d9e400000000000, 0x105031e2503da893f7ff1e21cf51243484000000000000000, 0x172ebad6ddc73c86d67c5faa71c245689c107950240000000000000000000, 0x20f1c22386aad976de4999f1b69e783e821874fb88b47314c400000000000000000000000, 0x2ed1176a72984a07caa29b916ba3b725e70ba94a813f259f63ed33aa64000000000000000000000000000, 0x12309ce54000, 0x52b7d2dcc80cd2e40000000, 0x178287f49c4a1d6622fb2ab400000000000, 0x12309ce54000, 0x52b7d2dcc80cd2e40000000, 0x178287f49c4a1d6622fb2ab400000000000, 0x9184e72a000, 0x14adf4b7320334b90000000, 0x2f050fe938943acc45f655680000000000, 0x9184e72a000, 0x14adf4b7320334b90000000, 0x2f050fe938943acc45f655680000000000, 0xe8d4a51000, 0x34f086f3b33b684000000, 0xc097ce7bc90715b34b9f10000000000, 0xe8d4a51000, 0x34f086f3b33b684000000, 0xc097ce7bc90715b34b9f10000000000, 0xe8d4a51000, 0x34f086f3b33b684000000, 0xc097ce7bc90715b34b9f10000000000, 0x1d1a94a2000, 0x69e10de76676d08000000, 0x1812f9cf7920e2b66973e20000000000, 0x1312d00, 0x5af3107a40000, 0x2b5e3af16b188000000, 0x19d971e4fe8401e74000000000, 0x13426172c74d822b878fe800000000000, 0x5bd5e313828182d6f8a51ecf200000000000000, 0xdaf3f04651d47b4c3c0cdd765f1140000000000000000, 0x3433d2d433f881d97ffd2d38fdd073db40000000000000000000, 0x7c75d695c2706ac5e97044c3b2d3ef5929948000000000000000000000, 0xb975d6b6ee39e436b3e2fd538e122b44e083ca812000000000000000000000000, 0x1ba2bfd0d5ff5b22493de1d6e27e73d7d5530f6dcdfa5400000000000000000000000000, 0x989680, 0x16bcc41e90000, 0x56bc75e2d631000000, 0x19d971e4fe8401e7400000000, 0x9a130b963a6c115c3c7f40000000000, 0x16f578c4e0a060b5be2947b3c8000000000000, 0x1b5e7e08ca3a8f6987819baecbe22800000000000000, 0x3433d2d433f881d97ffd2d38fdd073db400000000000000000, 0x3e3aeb4ae1383562f4b82261d969f7ac94ca40000000000000000000, 0x2e5d75adbb8e790dacf8bf54e3848ad13820f2a048000000000000000000000, 0x37457fa1abfeb644927bc3adc4fce7afaaa61edb9bf4a800000000000000000000000, 0xf4240, 0x3a352944000, 0x16345785d8a00000, 0xa968163f0a57b40000000, 0x64f964e68233a76f52000000000, 0x1812f9cf7920e2b66973e200000000000, 0x2deaf189c140c16b7c528f6790000000000000, 0x8c213d9da502de454526f422cc34000000000000000, 0x10b46c6cdd6e3e0828f4db456ff0c8ea00000000000000000, 0x13e9e4e4c2f34448a03aec4845928cb21b220000000000000000000, 0x25fb761c73f68e95a5dd62fc38f2ed6b15d0719000000000000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x246139ca80000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x12309ce540000000000000, 0x1312d000000000000, 0x1312d000000000000, 0x9896800000000000, 0x2d79883d20000000000000000, 0x2d79883d20000000000000000, 0xb5e620f48000000000000000, 0x2d79883d20000000000000000, 0x2d79883d20000000000000000, 0xb5e620f48000000000000000]

def blkSpecs : List (ℕ × BSpec) := [
  (17, s0),
  (17, s1),
  (17, s2),
  (17, s3),
  (17, s4),
  (17, s5),
  (17, s6),
  (17, s7),
  (17, s8),
  (17, s9),
  (8, s10),
  (6, s11),
  (7, s12),
  (7, s13),
  (36, s14),
  (21, s15),
  (28, s16),
  (28, s17),
  (28, s18),
  (28, s19),
  (28, s20),
  (28, s21),
  (28, s22),
  (28, s23),
  (59, s24),
  (41, s25),
  (34, s26),
  (22, s27),
  (42, s28),
  (28, s29),
  (42, s30),
  (28, s31),
  (42, s32),
  (28, s33),
  (56, s34),
  (56, s35),
  (6, s36),
  (16, s37),
  (14, s38),
  (12, s39),
  (10, s40),
  (8, s41),
  (6, s42),
  (4, s43),
  (2, s44),
  (3, s45),
  (3, s46),
  (3, s47),
  (3, s48),
  (3, s49),
  (3, s50),
  (3, s51),
  (3, s52),
  (3, s53),
  (3, s54),
  (3, s55),
  (20, s56),
  (4, s57),
  (10, s58),
  (20, s59),
  (4, s60),
  (10, s61),
  (10, s62),
  (20, s63),
  (4, s64),
  (10, s65),
  (10, s66),
  (20, s67),
  (4, s68),
  (10, s69),
  (4, s70),
  (4, s71),
  (10, s72),
  (16, s73),
  (16, s74),
  (13, s75),
  (13, s76),
  (10, s77),
  (10, s78),
  (7, s79),
  (7, s80)]

def nnSpecs : List (List Part) := [ps_nn0, ps_nn1, ps_nn2, ps_nn3, ps_nn4, ps_nn5, ps_nn6, ps_nn7, ps_nn8, ps_nn9, ps_nn10, ps_nn11, ps_nn12, ps_nn13, ps_nn14, ps_nn15, ps_nn16, ps_nn17, ps_nn18, ps_nn19, ps_nn20, ps_nn21, ps_nn22, ps_nn23, ps_nn24, ps_nn25, ps_nn26, ps_nn27]

def wSpecs : List WSpecZ := [
  .plain (one3),
  .plain ([((0, 0, 0), 1), ((1, 0, 0), 1)]),
  .plain ([((0, 0, 0), 1), ((1, 0, 0), -1)]),
  .plain ([((0, 0, 0), 1 / 2), ((2, 0, 0), -1 / 2)]),
  .plain ([((0, 0, 0), 1 / 2), ((0, 2, 0), -1 / 2)]),
  .plain ([((0, 0, 0), 1 / 2), ((0, 0, 2), -1 / 2)]),
  .plain ((uvt sc 0 0 2).det),
  .plain ((uvt sc 0 1 3).det),
  .plain ((uvt sc 1 1 4).det),
  .plain ((uvt sc 2 2 2).det),
  .plain (linN [(1, (uvt sc 0 1 3).u), (-1, (uvt sc 0 1 3).v)]),
  .plain (mulN (linN [(1, one3), (-1, [((1, 0, 0), 1)])]) (linN [(1, one3), (-1, [((0, 1, 0), 1)])])),
  .plain (mulN (linN [(1, one3), (-1, [((1, 0, 0), 1)])]) (linN [(1, one3), (1, [((0, 1, 0), 1)])])),
  .plain (mulN (linN [(1, one3), (1, [((1, 0, 0), 1)])]) (linN [(1, one3), (-1, [((0, 1, 0), 1)])])),
  .plain (mulN (linN [(1, one3), (1, [((1, 0, 0), 1)])]) (linN [(1, one3), (1, [((0, 1, 0), 1)])])),
  .plain (linN [(4, mulN (uvt sc 0 0 2).u (uvt sc 0 0 2).u), (-1, one3), (-3, (uvt sc 0 0 2).t)]),
  .plain (linN [(1, (uvt sc 2 2 2).det), (-((6122167 / 10000000 : ℚ) ^ 2), triD_cs (uvt sc 2 2 2))]),
  .plain (linN [(-1, (uvt sc 2 2 2).det), ((3078309 / 5000000 : ℚ) ^ 2, triD_cs (uvt sc 2 2 2))]),
  .plain (linN [(1, one3), (1, (uvt sc 2 2 2).t), (-1, (uvt sc 2 2 2).u), (-1, (uvt sc 2 2 2).v)]),
  .plain (powN (uvt sc 0 0 2).su 1),
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 0 0 2).su) 19,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 0 0 2).su) 20,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 0 0 2).su) 21,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 0 0 2).su) 22,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 0 0 2).su) 23,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 0 0 2).su) 24,
  .plain (powN (uvt sc 1 1 4).su 1),
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 1 1 4).su) 26,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 1 1 4).su) 27,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 1 1 4).su) 28,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 1 1 4).su) 29,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 1 1 4).su) 30,
  wspecZ_powStep 0xb5e620f480000 ((uvt sc 1 1 4).su) 31,
  .plain ((uvt sc 0 0 2).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) 33,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) 33 34,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) 34 35,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) 35 36,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) 36 37,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 0 2) 37 38,
  .plain ((uvt sc 0 1 3).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) 40,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) 40 41,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) 41 42,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) 42 43,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) 43 44,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 0 1 3) 44 45,
  .plain ((uvt sc 1 1 4).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) 47,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) 47 48,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) 48 49,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) 49 50,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) 50 51,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 1 1 4) 51 52,
  .plain ((uvtPBB sc).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) 54,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvtPBB sc) 54 55,
  .plain ((uvtPBO sc).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) 57,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvtPBO sc) 57 58,
  .plain ((uvtPOB sc).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) 60,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvtPOB sc) 60 61,
  .plain ((uvtPOO sc).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) 63,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvtPOO sc) 63 64,
  .plain ((uvtQyzx sc).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) 66,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvtQyzx sc) 66 67,
  .plain ((uvtQxzy sc).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) 69,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvtQxzy sc) 69 70,
  .plain ((uvt sc 2 2 2).q 1),
  wspecZ_q2 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) 72,
  wspecZ_qStep 0x1312d00 0x1312d00 0x1312d00 (uvt sc 2 2 2) 72 73,
  .plain (powN (uvtT2 sc).su 1),
  wspecZ_powStep 0xb5e620f480000 ((uvtT2 sc).su) 75,
  wspecZ_powStep 0xb5e620f480000 ((uvtT2 sc).su) 76,
  .plain ((legS (crd3 sc 0 0) 1).1),
  wspecZ_leg2 0x1312d00 (crd3 sc 0 0) 78,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 1 78 79,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 2 79 80,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 3 80 81,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 4 81 82,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 5 82 83,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 6 83 84,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 7 84 85,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 8 85 86,
  wspecZ_legStep 0x1312d00 (crd3 sc 0 0) 9 86 87,
  .plain ((legS (crd3 sc 1 0) 1).1),
  wspecZ_leg2 0x1312d00 (crd3 sc 1 0) 89,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 1 89 90,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 2 90 91,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 3 91 92,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 4 92 93,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 5 93 94,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 6 94 95,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 7 95 96,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 8 96 97,
  wspecZ_legStep 0x1312d00 (crd3 sc 1 0) 9 97 98,
  .plain ((legS (crd3 sc 2 2) 1).1),
  wspecZ_leg2 0x1312d00 (crd3 sc 2 2) 100,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 1 100 101,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 2 101 102,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 3 102 103,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 4 103 104,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 5 104 105,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 6 105 106,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 7 106 107,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 8 107 108,
  wspecZ_legStep 0x1312d00 (crd3 sc 2 2) 9 108 109,
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 12),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 12),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 11),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 11),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 10),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 10),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 9),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 9),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 8),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 8),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) ((uvt sc 0 0 2).t) (tou3 ch3 7),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).t) (tou3 ch3 7),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 12),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 12),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 11),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 11),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 10),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 10),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 9),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 9),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 8),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 8),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).v) ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).t) (tou3 ch3 7),
  wspecZ_mulTou 0x1312d00 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) ((uvt sc 1 1 4).t) (tou3 ch3 7),
  wspecZ_mulSumTou 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 0 2).u) ((uvt sc 0 0 2).v) (tou3 ch1 13),
  wspecZ_mulSumTou 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 0 1 3).u) ((uvt sc 0 1 3).v) (tou3 ch1 13),
  wspecZ_mulSumTou 0x1312d00 0x1312d00 0x10000000000 ((uvt sc 1 1 4).u) ((uvt sc 1 1 4).v) (tou3 ch1 13),
  wspecZ_dirPoly 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (1),
  wspecZ_dirPoly 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (1),
  wspecZ_dirPoly 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (1),
  wspecZ_dirPoly 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 0 2 12 ch3 ch1 E3_12 E1_12 (-1),
  wspecZ_dirPoly 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 0 1 3 12 ch3 ch1 E3_12 E1_12 (-1),
  wspecZ_dirPoly 0x1312d00 0x1312d00 0x10000000000 0x10000000000 0x1000000000000 0x1000000000000 sc 1 1 4 12 ch3 ch1 E3_12 E1_12 (-1)]


end Thomson.CapW2
