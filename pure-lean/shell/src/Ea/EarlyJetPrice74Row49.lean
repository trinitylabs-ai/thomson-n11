import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger49 : tracks (all 49) (ledger 49) := by decide +kernel
#time theorem packet49 : align (all 49).terms (rows (menu 49).source) = true := by decide +kernel
#time theorem row49 : Pass (pick 49) change (all 49) := by decide +kernel
#time theorem ledger50 : tracks (all 50) (ledger 50) := by decide +kernel
#time theorem packet50 : align (all 50).terms (rows (menu 50).source) = true := by decide +kernel
#time theorem row50 : Pass (pick 50) change (all 50) := by decide +kernel
#time theorem ledger51 : tracks (all 51) (ledger 51) := by decide +kernel
#time theorem packet51 : align (all 51).terms (rows (menu 51).source) = true := by decide +kernel
#time theorem row51 : Pass (pick 51) change (all 51) := by decide +kernel
#print axioms row51
end Thomson.EarlyJet.Price74
