import PrismWalk092
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w5_7_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 5) 7) 10) = true := by decide +kernel
theorem w5_7_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 5) 7) 11) = true := by decide +kernel
theorem w5_7_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 5) 7) 12) = true := by decide +kernel
theorem w5_7_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 5) 7) 13) = true := by decide +kernel
theorem w5_7_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 5) 7) 14) = true := by decide +kernel
theorem w5_7_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 5) 7) 15) = true := by decide +kernel
theorem w5_7_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 5) 7) 16) = true := by decide +kernel
theorem w5_7_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 5) 7) 17) = true := by decide +kernel
theorem w5_7_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 5) 7) 18) = true := by decide +kernel
theorem w5_7_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 5) 7) 19) = true := by decide +kernel
theorem w5_7 : walk frozen 4 7 (add frozen (add frozen empty 5) 7) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 7 3 (add frozen (add frozen empty 5) 7)) w5_7_7) w5_7_8) w5_7_9) w5_7_10) w5_7_11) w5_7_12) w5_7_13) w5_7_14) w5_7_15) w5_7_16) w5_7_17) w5_7_18) w5_7_19)
end Thomson.Prism.Route
