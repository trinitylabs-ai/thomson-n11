import PrismBook
namespace Thomson.Prism.Route
set_option maxHeartbeats 5200000
set_option maxRecDepth 9800
theorem box_0_0_0 :
  walk frozen 3 0 (add frozen (add frozen (add frozen empty 0) 0) 0) = true := by decide +kernel
end Thomson.Prism.Route
