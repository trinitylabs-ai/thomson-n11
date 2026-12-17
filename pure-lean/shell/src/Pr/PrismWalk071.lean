import PrismWalk070
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w3_4_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 3) 4) 10) = true := by decide +kernel
theorem w3_4_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 3) 4) 11) = true := by decide +kernel
theorem w3_4_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 3) 4) 12) = true := by decide +kernel
theorem w3_4_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 3) 4) 13) = true := by decide +kernel
theorem w3_4_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 3) 4) 14) = true := by decide +kernel
theorem w3_4_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 3) 4) 15) = true := by decide +kernel
theorem w3_4_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 3) 4) 16) = true := by decide +kernel
theorem w3_4_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 3) 4) 17) = true := by decide +kernel
theorem w3_4_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 3) 4) 18) = true := by decide +kernel
theorem w3_4_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 3) 4) 19) = true := by decide +kernel
theorem w3_4 : walk frozen 4 4 (add frozen (add frozen empty 3) 4) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 4 3 (add frozen (add frozen empty 3) 4)) w3_4_4) w3_4_5) w3_4_6) w3_4_7) w3_4_8) w3_4_9) w3_4_10) w3_4_11) w3_4_12) w3_4_13) w3_4_14) w3_4_15) w3_4_16) w3_4_17) w3_4_18) w3_4_19)
theorem w3_5_5 : walk frozen 3 5 (add frozen (add frozen (add frozen empty 3) 5) 5) = true := by decide +kernel
end Thomson.Prism.Route
