import MatchTables731
import Data731
namespace Thomson.R731
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem all_rows : ∀ i, tabOK i (tables i) := by decide +kernel
end Thomson.R731
#print axioms Thomson.R731.all_rows
