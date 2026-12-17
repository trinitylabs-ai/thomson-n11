import PrismWalk061
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w2_7_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 2) 7) 8) = true := by decide +kernel
theorem w2_7_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 2) 7) 9) = true := by decide +kernel
theorem w2_7_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 2) 7) 10) = true := by decide +kernel
theorem w2_7_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 2) 7) 11) = true := by decide +kernel
theorem w2_7_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 2) 7) 12) = true := by decide +kernel
theorem w2_7_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 2) 7) 13) = true := by decide +kernel
theorem w2_7_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 2) 7) 14) = true := by decide +kernel
theorem w2_7_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 2) 7) 15) = true := by decide +kernel
theorem w2_7_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 2) 7) 16) = true := by decide +kernel
theorem w2_7_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 2) 7) 17) = true := by decide +kernel
theorem w2_7_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 2) 7) 18) = true := by decide +kernel
theorem w2_7_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 2) 7) 19) = true := by decide +kernel
theorem w2_7 : walk frozen 4 7 (add frozen (add frozen empty 2) 7) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 7 3 (add frozen (add frozen empty 2) 7)) w2_7_7) w2_7_8) w2_7_9) w2_7_10) w2_7_11) w2_7_12) w2_7_13) w2_7_14) w2_7_15) w2_7_16) w2_7_17) w2_7_18) w2_7_19)
end Thomson.Prism.Route
