import PrismWalk067
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w3_3_8 : walk frozen 3 8 (add frozen (add frozen (add frozen empty 3) 3) 8) = true := by decide +kernel
theorem w3_3_9 : walk frozen 3 9 (add frozen (add frozen (add frozen empty 3) 3) 9) = true := by decide +kernel
theorem w3_3_10 : walk frozen 3 10 (add frozen (add frozen (add frozen empty 3) 3) 10) = true := by decide +kernel
theorem w3_3_11 : walk frozen 3 11 (add frozen (add frozen (add frozen empty 3) 3) 11) = true := by decide +kernel
theorem w3_3_12 : walk frozen 3 12 (add frozen (add frozen (add frozen empty 3) 3) 12) = true := by decide +kernel
theorem w3_3_13 : walk frozen 3 13 (add frozen (add frozen (add frozen empty 3) 3) 13) = true := by decide +kernel
theorem w3_3_14 : walk frozen 3 14 (add frozen (add frozen (add frozen empty 3) 3) 14) = true := by decide +kernel
theorem w3_3_15 : walk frozen 3 15 (add frozen (add frozen (add frozen empty 3) 3) 15) = true := by decide +kernel
theorem w3_3_16 : walk frozen 3 16 (add frozen (add frozen (add frozen empty 3) 3) 16) = true := by decide +kernel
theorem w3_3_17 : walk frozen 3 17 (add frozen (add frozen (add frozen empty 3) 3) 17) = true := by decide +kernel
theorem w3_3_18 : walk frozen 3 18 (add frozen (add frozen (add frozen empty 3) 3) 18) = true := by decide +kernel
theorem w3_3_19 : walk frozen 3 19 (add frozen (add frozen (add frozen empty 3) 3) 19) = true := by decide +kernel
theorem w3_3 : walk frozen 4 3 (add frozen (add frozen empty 3) 3) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 3 3 (add frozen (add frozen empty 3) 3)) w3_3_3) w3_3_4) w3_3_5) w3_3_6) w3_3_7) w3_3_8) w3_3_9) w3_3_10) w3_3_11) w3_3_12) w3_3_13) w3_3_14) w3_3_15) w3_3_16) w3_3_17) w3_3_18) w3_3_19)
end Thomson.Prism.Route
