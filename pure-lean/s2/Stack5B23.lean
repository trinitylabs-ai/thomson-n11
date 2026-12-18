import HarmonicBottle
import Stored5Done
namespace Thomson.Radix.Fan.Trace5
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
def r94 : Raw := []
theorem h94 : gridEq 15 (collect Stage5.batch 94) (raw r94) = true := by decide +kernel
def r95 : Raw := []
theorem h95 : gridEq 15 (collect Stage5.batch 95) (raw r95) = true := by decide +kernel
end Thomson.Radix.Fan.Trace5
