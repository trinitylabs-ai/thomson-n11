import CapCeil.CapW05Degree
import CapCeil.CapW0Setup
namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg34to85 : allBlkKeysOK (supp3 sc nt) W [(56, s34), (56, s35), (6, s36), (16, s37), (14, s38), (12, s39), (10, s40), (8, s41), (6, s42), (4, s43), (2, s44), (3, s45), (3, s46), (3, s47), (3, s48), (3, s49), (3, s50), (3, s51), (3, s52), (3, s53), (3, s54), (3, s55), (56, s56), (20, s57), (35, s58), (56, s59), (20, s60), (35, s61), (35, s62), (56, s63), (20, s64), (35, s65), (35, s66), (56, s67), (20, s68), (35, s69), (20, s70), (20, s71), (35, s72), (20, s73), (20, s74), (17, s75), (17, s76), (14, s77), (14, s78), (11, s79), (11, s80), (8, s81), (8, s82), (5, s83), (5, s84)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(56, s34), (56, s35), (6, s36), (16, s37), (14, s38), (12, s39), (10, s40), (8, s41), (6, s42), (4, s43), (2, s44), (3, s45), (3, s46), (3, s47), (3, s48), (3, s49), (3, s50), (3, s51), (3, s52), (3, s53), (3, s54), (3, s55), (56, s56), (20, s57), (35, s58), (56, s59), (20, s60), (35, s61), (35, s62), (56, s63), (20, s64), (35, s65), (35, s66), (56, s67), (20, s68), (35, s69), (20, s70), (20, s71), (35, s72), (20, s73), (20, s74), (17, s75), (17, s76), (14, s77), (14, s78), (11, s79), (11, s80), (8, s81), (8, s82), (5, s83), (5, s84)]) (by decide +kernel)
end Thomson.CapW0
