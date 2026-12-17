import PrismWalk047
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w1_11 : walk frozen 4 11 (add frozen (add frozen empty 1) 11) = true := by decide +kernel
theorem w1_12 : walk frozen 4 12 (add frozen (add frozen empty 1) 12) = true := by decide +kernel
theorem w1_13 : walk frozen 4 13 (add frozen (add frozen empty 1) 13) = true := by decide +kernel
theorem w1_14 : walk frozen 4 14 (add frozen (add frozen empty 1) 14) = true := by decide +kernel
theorem w1_15 : walk frozen 4 15 (add frozen (add frozen empty 1) 15) = true := by decide +kernel
theorem w1_16 : walk frozen 4 16 (add frozen (add frozen empty 1) 16) = true := by decide +kernel
theorem w1_17 : walk frozen 4 17 (add frozen (add frozen empty 1) 17) = true := by decide +kernel
theorem w1_18 : walk frozen 4 18 (add frozen (add frozen empty 1) 18) = true := by decide +kernel
theorem w1_19 : walk frozen 4 19 (add frozen (add frozen empty 1) 19) = true := by decide +kernel
theorem w1 : walk frozen 5 1 (add frozen empty 1) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 1 4 (add frozen empty 1)) w1_1) w1_2) w1_3) w1_4) w1_5) w1_6) w1_7) w1_8) w1_9) w1_10) w1_11) w1_12) w1_13) w1_14) w1_15) w1_16) w1_17) w1_18) w1_19)
end Thomson.Prism.Route
