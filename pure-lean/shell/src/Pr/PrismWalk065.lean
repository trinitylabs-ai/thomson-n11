import PrismWalk064
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_11 : walk frozen 4 11 (add frozen (add frozen empty 2) 11) = true := by decide +kernel
theorem w2_12 : walk frozen 4 12 (add frozen (add frozen empty 2) 12) = true := by decide +kernel
theorem w2_13 : walk frozen 4 13 (add frozen (add frozen empty 2) 13) = true := by decide +kernel
theorem w2_14 : walk frozen 4 14 (add frozen (add frozen empty 2) 14) = true := by decide +kernel
theorem w2_15 : walk frozen 4 15 (add frozen (add frozen empty 2) 15) = true := by decide +kernel
theorem w2_16 : walk frozen 4 16 (add frozen (add frozen empty 2) 16) = true := by decide +kernel
theorem w2_17 : walk frozen 4 17 (add frozen (add frozen empty 2) 17) = true := by decide +kernel
theorem w2_18 : walk frozen 4 18 (add frozen (add frozen empty 2) 18) = true := by decide +kernel
theorem w2_19 : walk frozen 4 19 (add frozen (add frozen empty 2) 19) = true := by decide +kernel
theorem w2 : walk frozen 5 2 (add frozen empty 2) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 2 4 (add frozen empty 2)) w2_2) w2_3) w2_4) w2_5) w2_6) w2_7) w2_8) w2_9) w2_10) w2_11) w2_12) w2_13) w2_14) w2_15) w2_16) w2_17) w2_18) w2_19)
end Thomson.Prism.Route
