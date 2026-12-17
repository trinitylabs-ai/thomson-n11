import PrismWalk109
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w9_11 : walk frozen 4 11 (add frozen (add frozen empty 9) 11) = true := by decide +kernel
theorem w9_12 : walk frozen 4 12 (add frozen (add frozen empty 9) 12) = true := by decide +kernel
theorem w9_13 : walk frozen 4 13 (add frozen (add frozen empty 9) 13) = true := by decide +kernel
theorem w9_14 : walk frozen 4 14 (add frozen (add frozen empty 9) 14) = true := by decide +kernel
theorem w9_15 : walk frozen 4 15 (add frozen (add frozen empty 9) 15) = true := by decide +kernel
theorem w9_16 : walk frozen 4 16 (add frozen (add frozen empty 9) 16) = true := by decide +kernel
theorem w9_17 : walk frozen 4 17 (add frozen (add frozen empty 9) 17) = true := by decide +kernel
theorem w9_18 : walk frozen 4 18 (add frozen (add frozen empty 9) 18) = true := by decide +kernel
theorem w9_19 : walk frozen 4 19 (add frozen (add frozen empty 9) 19) = true := by decide +kernel
theorem w9 : walk frozen 5 9 (add frozen empty 9) = true := done (more (more (more (more (more (more (more (more (more (more (more (zero 9 4 (add frozen empty 9)) w9_9) w9_10) w9_11) w9_12) w9_13) w9_14) w9_15) w9_16) w9_17) w9_18) w9_19)
end Thomson.Prism.Route
