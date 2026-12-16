import CapCeil.CapW6Data
import CapCeil.CapWFast

/-! # Covering radius w6: pure-kernel scheme, support & polynomial checks (`decide +kernel`) -/

namespace Thomson.CapW6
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

theorem cst0 : cstOK2 sc 0 (149581 / 250000 : ℚ) (3009077 / 5000000 : ℚ) := by decide +kernel
theorem cst1 : cstOK2 sc 1 (-1) (3009077 / 5000000 : ℚ) := by decide +kernel
theorem cst2 : cstOK2 sc 2 (-1) (283449 / 500000 : ℚ) := by decide +kernel
theorem cst3 : cstOK2 sc 3 (-1) (283449 / 500000 : ℚ) := by decide +kernel
theorem cst4 : cstOK2 sc 4 (-1) (283449 / 500000 : ℚ) := by decide +kernel
theorem hr2 : (0 : ℚ) < (sc.cst 2).2.1 := by decide +kernel
theorem lim1 : (1 : ℚ) ≤ limT := by decide +kernel
theorem hw_box : ∀ g < 5, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
    1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT := by decide +kernel
theorem claim_eq : cert.claim = 1623971120337 / 40000000000 := by decide +kernel

def S_W : List ℤ := [0x1, 0x1, 0x1, 0x2, 0x2, 0x2, 0x2b5e3af16b1880000, 0x2b5e3af16b1880000, 0x2b5e3af16b1880000, 0x6f05b59d3b20000, 0x989680, 0x1, 0x1, 0x1, 0x1, 0x2d79883d2000, 0x1a784379d99db4200000, 0x295be96e64066972000000, 0xf4240, 0xb5e620f48000, 0x1027e72f1f128130880000000, 0x16f578c4e0a060b5be2947b3c800000000000, 0x20a063c4a07b5127effe3c439ea2486908000000000000000, 0x2e5d75adbb8e790dacf8bf54e3848ad13820f2a0480000000000000000000, 0x41e384470d55b2edbc9333e36d3cf07d0430e9f71168e6298800000000000000000000000, 0xb5e620f48000, 0x1027e72f1f128130880000000, 0x16f578c4e0a060b5be2947b3c800000000000, 0x20a063c4a07b5127effe3c439ea2486908000000000000000, 0x2e5d75adbb8e790dacf8bf54e3848ad13820f2a0480000000000000000000, 0x41e384470d55b2edbc9333e36d3cf07d0430e9f71168e6298800000000000000000000000, 0x5af3107a4000, 0x813f3978f894098440000000, 0xb7abc627050305adf14a3d9e400000000000, 0x105031e2503da893f7ff1e21cf51243484000000000000000, 0x172ebad6ddc73c86d67c5faa71c245689c107950240000000000000000000, 0x20f1c22386aad976de4999f1b69e783e821874fb88b47314c400000000000000000000000, 0x5af3107a4000, 0x813f3978f894098440000000, 0xb7abc627050305adf14a3d9e400000000000, 0x105031e2503da893f7ff1e21cf51243484000000000000000, 0x172ebad6ddc73c86d67c5faa71c245689c107950240000000000000000000, 0x20f1c22386aad976de4999f1b69e783e821874fb88b47314c400000000000000000000000, 0x5af3107a4000, 0x813f3978f894098440000000, 0xb7abc627050305adf14a3d9e400000000000, 0x105031e2503da893f7ff1e21cf51243484000000000000000, 0x172ebad6ddc73c86d67c5faa71c245689c107950240000000000000000000, 0x20f1c22386aad976de4999f1b69e783e821874fb88b47314c400000000000000000000000, 0x9184e72a000, 0x14adf4b7320334b90000000, 0x2f050fe938943acc45f655680000000000, 0x9184e72a000, 0x14adf4b7320334b90000000, 0x2f050fe938943acc45f655680000000000, 0x9184e72a000, 0x14adf4b7320334b90000000, 0x2f050fe938943acc45f655680000000000, 0x9184e72a000, 0x14adf4b7320334b90000000, 0x2f050fe938943acc45f655680000000000, 0xe8d4a51000, 0x34f086f3b33b684000000, 0xc097ce7bc90715b34b9f10000000000, 0xe8d4a51000, 0x34f086f3b33b684000000, 0xc097ce7bc90715b34b9f10000000000, 0xe8d4a51000, 0x34f086f3b33b684000000, 0xc097ce7bc90715b34b9f10000000000, 0x1d1a94a2000, 0x69e10de76676d08000000, 0x1812f9cf7920e2b66973e20000000000]

def blkSpecs : List (ℕ × BSpec) := [
  (13, s0),
  (13, s1),
  (13, s2),
  (13, s3),
  (13, s4),
  (13, s5),
  (13, s6),
  (13, s7),
  (13, s8),
  (13, s9),
  (7, s10),
  (5, s11),
  (6, s12),
  (6, s13),
  (28, s14),
  (15, s15),
  (21, s16),
  (21, s17),
  (21, s18),
  (21, s19),
  (21, s20),
  (21, s21),
  (21, s22),
  (21, s23),
  (50, s24),
  (34, s25),
  (22, s26),
  (13, s27),
  (34, s28),
  (22, s29),
  (34, s30),
  (22, s31),
  (34, s32),
  (22, s33),
  (56, s34),
  (56, s35),
  (5, s36),
  (14, s37),
  (12, s38),
  (10, s39),
  (8, s40),
  (6, s41),
  (4, s42),
  (2, s43),
  (20, s44),
  (4, s45),
  (10, s46),
  (20, s47),
  (4, s48),
  (10, s49),
  (10, s50),
  (20, s51),
  (4, s52),
  (10, s53),
  (10, s54),
  (20, s55),
  (4, s56),
  (10, s57),
  (4, s58),
  (4, s59),
  (10, s60),
  (8, s61),
  (8, s62),
  (6, s63),
  (6, s64),
  (4, s65),
  (4, s66),
  (2, s67),
  (2, s68)]

def nnSpecs : List (List Part) := []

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
  .plain (linN [(1, (uvt sc 2 2 2).det), (-((149581 / 250000 : ℚ) ^ 2), triD_cs (uvt sc 2 2 2))]),
  .plain (linN [(-1, (uvt sc 2 2 2).det), ((3009077 / 5000000 : ℚ) ^ 2, triD_cs (uvt sc 2 2 2))]),
  .plain (linN [(1, one3), (1, (uvt sc 2 2 2).t), (-1, (uvt sc 2 2 2).u), (-1, (uvt sc 2 2 2).v)]),
  .plain (powN (uvt sc 0 0 2).su 1),
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 0 0 2).su) 19,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 0 0 2).su) 20,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 0 0 2).su) 21,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 0 0 2).su) 22,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 0 0 2).su) 23,
  .plain (powN (uvt sc 1 1 4).su 1),
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 1 1 4).su) 25,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 1 1 4).su) 26,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 1 1 4).su) 27,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 1 1 4).su) 28,
  wspecZ_powStep 0x2d79883d20000 ((uvt sc 1 1 4).su) 29,
  .plain ((uvt sc 0 0 2).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvt sc 0 0 2) 31,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 0 2) 31 32,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 0 2) 32 33,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 0 2) 33 34,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 0 2) 34 35,
  .plain ((uvt sc 0 1 3).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvt sc 0 1 3) 37,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 1 3) 37 38,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 1 3) 38 39,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 1 3) 39 40,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 0 1 3) 40 41,
  .plain ((uvt sc 1 1 4).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvt sc 1 1 4) 43,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 1 1 4) 43 44,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 1 1 4) 44 45,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 1 1 4) 45 46,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 1 1 4) 46 47,
  .plain ((uvtPBB sc).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvtPBB sc) 49,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvtPBB sc) 49 50,
  .plain ((uvtPBO sc).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvtPBO sc) 52,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvtPBO sc) 52 53,
  .plain ((uvtPOB sc).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvtPOB sc) 55,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvtPOB sc) 55 56,
  .plain ((uvtPOO sc).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvtPOO sc) 58,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvtPOO sc) 58 59,
  .plain ((uvtQyzx sc).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvtQyzx sc) 61,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvtQyzx sc) 61 62,
  .plain ((uvtQxzy sc).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvtQxzy sc) 64,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvtQxzy sc) 64 65,
  .plain ((uvt sc 2 2 2).q 1),
  wspecZ_q2 0x989680 0x989680 0x989680 (uvt sc 2 2 2) 67,
  wspecZ_qStep 0x989680 0x989680 0x989680 (uvt sc 2 2 2) 67 68,
  .plain (powN (uvtT2 sc).su 1),
  wspecZ_powStep 0x2d79883d20000 ((uvtT2 sc).su) 70,
  wspecZ_powStep 0x2d79883d20000 ((uvtT2 sc).su) 71]


end Thomson.CapW6
