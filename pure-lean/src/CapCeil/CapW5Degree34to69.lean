import CapCeil.CapW05Degree
import CapCeil.CapW5Setup
namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg34to69 : allBlkKeysOK (supp3 sc nt) W [(56, s34), (56, s35), (5, s36), (14, s37), (12, s38), (10, s39), (8, s40), (6, s41), (4, s42), (2, s43), (20, s44), (4, s45), (10, s46), (20, s47), (4, s48), (10, s49), (10, s50), (20, s51), (4, s52), (10, s53), (10, s54), (20, s55), (4, s56), (10, s57), (4, s58), (4, s59), (10, s60), (8, s61), (8, s62), (6, s63), (6, s64), (4, s65), (4, s66), (2, s67), (2, s68)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(56, s34), (56, s35), (5, s36), (14, s37), (12, s38), (10, s39), (8, s40), (6, s41), (4, s42), (2, s43), (20, s44), (4, s45), (10, s46), (20, s47), (4, s48), (10, s49), (10, s50), (20, s51), (4, s52), (10, s53), (10, s54), (20, s55), (4, s56), (10, s57), (4, s58), (4, s59), (10, s60), (8, s61), (8, s62), (6, s63), (6, s64), (4, s65), (4, s66), (2, s67), (2, s68)]) (by decide +kernel)
end Thomson.CapW5
