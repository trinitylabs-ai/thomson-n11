import PrismWalk095
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w5_11 : walk frozen 4 11 (add frozen (add frozen empty 5) 11) = true := by decide +kernel
theorem w5_12 : walk frozen 4 12 (add frozen (add frozen empty 5) 12) = true := by decide +kernel
theorem w5_13 : walk frozen 4 13 (add frozen (add frozen empty 5) 13) = true := by decide +kernel
theorem w5_14 : walk frozen 4 14 (add frozen (add frozen empty 5) 14) = true := by decide +kernel
theorem w5_15 : walk frozen 4 15 (add frozen (add frozen empty 5) 15) = true := by decide +kernel
theorem w5_16 : walk frozen 4 16 (add frozen (add frozen empty 5) 16) = true := by decide +kernel
theorem w5_17 : walk frozen 4 17 (add frozen (add frozen empty 5) 17) = true := by decide +kernel
theorem w5_18 : walk frozen 4 18 (add frozen (add frozen empty 5) 18) = true := by decide +kernel
theorem w5_19 : walk frozen 4 19 (add frozen (add frozen empty 5) 19) = true := by decide +kernel
theorem w5 : walk frozen 5 5 (add frozen empty 5) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 5 4 (add frozen empty 5)) w5_5) w5_6) w5_7) w5_8) w5_9) w5_10) w5_11) w5_12) w5_13) w5_14) w5_15) w5_16) w5_17) w5_18) w5_19)
theorem w6_6_6 : walk frozen 3 6 (add frozen (add frozen (add frozen empty 6) 6) 6) = true := by decide +kernel
end Thomson.Prism.Route
