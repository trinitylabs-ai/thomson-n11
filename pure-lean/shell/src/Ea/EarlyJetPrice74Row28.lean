import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger28 : tracks (all 28) (ledger 28) := by decide +kernel
#time theorem packet28 : align (all 28).terms (rows (menu 28).source) = true := by decide +kernel
#time theorem row28 : Pass (pick 28) change (all 28) := by decide +kernel
#time theorem ledger29 : tracks (all 29) (ledger 29) := by decide +kernel
#time theorem packet29 : align (all 29).terms (rows (menu 29).source) = true := by decide +kernel
#time theorem row29 : Pass (pick 29) change (all 29) := by decide +kernel
#time theorem ledger30 : tracks (all 30) (ledger 30) := by decide +kernel
#time theorem packet30 : align (all 30).terms (rows (menu 30).source) = true := by decide +kernel
#time theorem row30 : Pass (pick 30) change (all 30) := by decide +kernel
#print axioms row30
end Thomson.EarlyJet.Price74
