import PrismWalk107
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w8_11 : walk frozen 4 11 (add frozen (add frozen empty 8) 11) = true := by decide +kernel
theorem w8_12 : walk frozen 4 12 (add frozen (add frozen empty 8) 12) = true := by decide +kernel
theorem w8_13 : walk frozen 4 13 (add frozen (add frozen empty 8) 13) = true := by decide +kernel
theorem w8_14 : walk frozen 4 14 (add frozen (add frozen empty 8) 14) = true := by decide +kernel
theorem w8_15 : walk frozen 4 15 (add frozen (add frozen empty 8) 15) = true := by decide +kernel
theorem w8_16 : walk frozen 4 16 (add frozen (add frozen empty 8) 16) = true := by decide +kernel
theorem w8_17 : walk frozen 4 17 (add frozen (add frozen empty 8) 17) = true := by decide +kernel
theorem w8_18 : walk frozen 4 18 (add frozen (add frozen empty 8) 18) = true := by decide +kernel
theorem w8_19 : walk frozen 4 19 (add frozen (add frozen empty 8) 19) = true := by decide +kernel
theorem w8 : walk frozen 5 8 (add frozen empty 8) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (zero 8 4 (add frozen empty 8)) w8_8) w8_9) w8_10) w8_11) w8_12) w8_13) w8_14) w8_15) w8_16) w8_17) w8_18) w8_19)
end Thomson.Prism.Route
