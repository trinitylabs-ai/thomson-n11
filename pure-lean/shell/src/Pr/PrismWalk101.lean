import PrismWalk100
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w6_11 : walk frozen 4 11 (add frozen (add frozen empty 6) 11) = true := by decide +kernel
theorem w6_12 : walk frozen 4 12 (add frozen (add frozen empty 6) 12) = true := by decide +kernel
theorem w6_13 : walk frozen 4 13 (add frozen (add frozen empty 6) 13) = true := by decide +kernel
theorem w6_14 : walk frozen 4 14 (add frozen (add frozen empty 6) 14) = true := by decide +kernel
theorem w6_15 : walk frozen 4 15 (add frozen (add frozen empty 6) 15) = true := by decide +kernel
theorem w6_16 : walk frozen 4 16 (add frozen (add frozen empty 6) 16) = true := by decide +kernel
theorem w6_17 : walk frozen 4 17 (add frozen (add frozen empty 6) 17) = true := by decide +kernel
theorem w6_18 : walk frozen 4 18 (add frozen (add frozen empty 6) 18) = true := by decide +kernel
theorem w6_19 : walk frozen 4 19 (add frozen (add frozen empty 6) 19) = true := by decide +kernel
theorem w6 : walk frozen 5 6 (add frozen empty 6) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 6 4 (add frozen empty 6)) w6_6) w6_7) w6_8) w6_9) w6_10) w6_11) w6_12) w6_13) w6_14) w6_15) w6_16) w6_17) w6_18) w6_19)
theorem w7_7_7 : walk frozen 3 7 (add frozen (add frozen (add frozen empty 7) 7) 7) = true := by decide +kernel
end Thomson.Prism.Route
