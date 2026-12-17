import PrismWalk089
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w5_5_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 5) 5) 8) = true := by decide +kernel
theorem w5_5_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 5) 5) 9) = true := by decide +kernel
theorem w5_5_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 5) 5) 10) = true := by decide +kernel
theorem w5_5_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 5) 5) 11) = true := by decide +kernel
theorem w5_5_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 5) 5) 12) = true := by decide +kernel
theorem w5_5_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 5) 5) 13) = true := by decide +kernel
theorem w5_5_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 5) 5) 14) = true := by decide +kernel
theorem w5_5_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 5) 5) 15) = true := by decide +kernel
theorem w5_5_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 5) 5) 16) = true := by decide +kernel
theorem w5_5_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 5) 5) 17) = true := by decide +kernel
theorem w5_5_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 5) 5) 18) = true := by decide +kernel
theorem w5_5_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 5) 5) 19) = true := by decide +kernel
theorem w5_5 : walk frozen 4 5 (add frozen (add frozen empty 5) 5) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 5 3 (add frozen (add frozen empty 5) 5)) w5_5_5) w5_5_6) w5_5_7) w5_5_8) w5_5_9) w5_5_10) w5_5_11) w5_5_12) w5_5_13) w5_5_14) w5_5_15) w5_5_16) w5_5_17) w5_5_18) w5_5_19)
end Thomson.Prism.Route
