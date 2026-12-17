import PrismWalk025
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w0_11 : walk frozen 4 11 (add frozen (add frozen empty 0) 11) = true := by decide +kernel
theorem w0_12 : walk frozen 4 12 (add frozen (add frozen empty 0) 12) = true := by decide +kernel
theorem w0_13 : walk frozen 4 13 (add frozen (add frozen empty 0) 13) = true := by decide +kernel
theorem w0_14 : walk frozen 4 14 (add frozen (add frozen empty 0) 14) = true := by decide +kernel
theorem w0_15 : walk frozen 4 15 (add frozen (add frozen empty 0) 15) = true := by decide +kernel
theorem w0_16 : walk frozen 4 16 (add frozen (add frozen empty 0) 16) = true := by decide +kernel
theorem w0_17 : walk frozen 4 17 (add frozen (add frozen empty 0) 17) = true := by decide +kernel
theorem w0_18 : walk frozen 4 18 (add frozen (add frozen empty 0) 18) = true := by decide +kernel
theorem w0_19 : walk frozen 4 19 (add frozen (add frozen empty 0) 19) = true := by decide +kernel
theorem w0 : walk frozen 5 0 (add frozen empty 0) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 0 4 (add frozen empty 0)) w0_0) w0_1) w0_2) w0_3) w0_4) w0_5) w0_6) w0_7) w0_8) w0_9) w0_10) w0_11) w0_12) w0_13) w0_14) w0_15) w0_16) w0_17) w0_18) w0_19)
end Thomson.Prism.Route
