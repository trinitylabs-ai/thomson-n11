import CapCeil.CapW05Degree
import CapCeil.CapW4Setup
namespace Thomson.CapW4
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem deg34to81 : allBlkKeysOK (supp3 sc nt) W [(56, s34), (56, s35), (6, s36), (16, s37), (14, s38), (12, s39), (10, s40), (8, s41), (6, s42), (4, s43), (2, s44), (3, s45), (3, s46), (3, s47), (3, s48), (3, s49), (3, s50), (3, s51), (3, s52), (3, s53), (3, s54), (3, s55), (20, s56), (4, s57), (10, s58), (20, s59), (4, s60), (10, s61), (10, s62), (20, s63), (4, s64), (10, s65), (10, s66), (20, s67), (4, s68), (10, s69), (4, s70), (4, s71), (10, s72), (16, s73), (16, s74), (13, s75), (13, s76), (10, s77), (10, s78), (7, s79), (7, s80)] = true :=
  W05Degree.batch (s := sc) (nt := nt) (W := W) (xs := [(56, s34), (56, s35), (6, s36), (16, s37), (14, s38), (12, s39), (10, s40), (8, s41), (6, s42), (4, s43), (2, s44), (3, s45), (3, s46), (3, s47), (3, s48), (3, s49), (3, s50), (3, s51), (3, s52), (3, s53), (3, s54), (3, s55), (20, s56), (4, s57), (10, s58), (20, s59), (4, s60), (10, s61), (10, s62), (20, s63), (4, s64), (10, s65), (10, s66), (20, s67), (4, s68), (10, s69), (4, s70), (4, s71), (10, s72), (16, s73), (16, s74), (13, s75), (13, s76), (10, s77), (10, s78), (7, s79), (7, s80)]) (by decide +kernel)
end Thomson.CapW4
