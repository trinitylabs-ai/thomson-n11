import HarmonicBottle
import Stored725Done
namespace Thomson.Radix.Fan.Trace725
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
def r100 : Raw := []
theorem h100 : gridEq 16 (collect Stage725.batch 100) (raw r100) = true := by decide +kernel
def r101 : Raw := []
theorem h101 : gridEq 16 (collect Stage725.batch 101) (raw r101) = true := by decide +kernel
end Thomson.Radix.Fan.Trace725
