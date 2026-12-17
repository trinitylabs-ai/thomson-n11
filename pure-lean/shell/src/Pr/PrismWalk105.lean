import PrismWalk104
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w7_11 : walk frozen 4 11 (add frozen (add frozen empty 7) 11) = true := by decide +kernel
theorem w7_12 : walk frozen 4 12 (add frozen (add frozen empty 7) 12) = true := by decide +kernel
theorem w7_13 : walk frozen 4 13 (add frozen (add frozen empty 7) 13) = true := by decide +kernel
theorem w7_14 : walk frozen 4 14 (add frozen (add frozen empty 7) 14) = true := by decide +kernel
theorem w7_15 : walk frozen 4 15 (add frozen (add frozen empty 7) 15) = true := by decide +kernel
theorem w7_16 : walk frozen 4 16 (add frozen (add frozen empty 7) 16) = true := by decide +kernel
theorem w7_17 : walk frozen 4 17 (add frozen (add frozen empty 7) 17) = true := by decide +kernel
theorem w7_18 : walk frozen 4 18 (add frozen (add frozen empty 7) 18) = true := by decide +kernel
theorem w7_19 : walk frozen 4 19 (add frozen (add frozen empty 7) 19) = true := by decide +kernel
theorem w7 : walk frozen 5 7 (add frozen empty 7) = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 7 4 (add frozen empty 7)) w7_7) w7_8) w7_9) w7_10) w7_11) w7_12) w7_13) w7_14) w7_15) w7_16) w7_17) w7_18) w7_19)
end Thomson.Prism.Route
