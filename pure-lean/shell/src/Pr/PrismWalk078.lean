import PrismWalk077
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w3_11 : walk frozen 4 11 (add frozen (add frozen empty 3) 11) = true := by decide +kernel
theorem w3_12 : walk frozen 4 12 (add frozen (add frozen empty 3) 12) = true := by decide +kernel
theorem w3_13 : walk frozen 4 13 (add frozen (add frozen empty 3) 13) = true := by decide +kernel
theorem w3_14 : walk frozen 4 14 (add frozen (add frozen empty 3) 14) = true := by decide +kernel
theorem w3_15 : walk frozen 4 15 (add frozen (add frozen empty 3) 15) = true := by decide +kernel
theorem w3_16 : walk frozen 4 16 (add frozen (add frozen empty 3) 16) = true := by decide +kernel
theorem w3_17 : walk frozen 4 17 (add frozen (add frozen empty 3) 17) = true := by decide +kernel
theorem w3_18 : walk frozen 4 18 (add frozen (add frozen empty 3) 18) = true := by decide +kernel
theorem w3_19 : walk frozen 4 19 (add frozen (add frozen empty 3) 19) = true := by decide +kernel
theorem w3 : walk frozen 5 3 (add frozen empty 3) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 3 4 (add frozen empty 3)) w3_3) w3_4) w3_5) w3_6) w3_7) w3_8) w3_9) w3_10) w3_11) w3_12) w3_13) w3_14) w3_15) w3_16) w3_17) w3_18) w3_19)
end Thomson.Prism.Route
