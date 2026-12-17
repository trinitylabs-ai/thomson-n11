import PrismWalk112
namespace Thomson.Prism.Route
set_option maxHeartbeats 6900000
set_option maxRecDepth 12000
theorem w12 : walk frozen 5 12 (add frozen empty 12) = true := by decide +kernel
theorem w13 : walk frozen 5 13 (add frozen empty 13) = true := by decide +kernel
theorem w14 : walk frozen 5 14 (add frozen empty 14) = true := by decide +kernel
theorem w15 : walk frozen 5 15 (add frozen empty 15) = true := by decide +kernel
theorem w16 : walk frozen 5 16 (add frozen empty 16) = true := by decide +kernel
theorem w17 : walk frozen 5 17 (add frozen empty 17) = true := by decide +kernel
theorem w18 : walk frozen 5 18 (add frozen empty 18) = true := by decide +kernel
theorem w19 : walk frozen 5 19 (add frozen empty 19) = true := by decide +kernel
theorem w : walk frozen 6 0 empty = true := done (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (zero 0 5 empty) w0) w1) w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16) w17) w18) w19)
theorem complete : audit frozen = true := w
#print axioms complete
end Thomson.Prism.Route
