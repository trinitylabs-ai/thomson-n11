import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger01 : tracks (all 1) (ledger 1) := by decide +kernel
#time theorem packet01 : align (all 1).terms (rows (menu 1).source) = true := by decide +kernel
#time theorem row01 : Pass (pick 1) change (all 1) := by decide +kernel
#time theorem ledger02 : tracks (all 2) (ledger 2) := by decide +kernel
#time theorem packet02 : align (all 2).terms (rows (menu 2).source) = true := by decide +kernel
#time theorem row02 : Pass (pick 2) change (all 2) := by decide +kernel
#time theorem ledger03 : tracks (all 3) (ledger 3) := by decide +kernel
#time theorem packet03 : align (all 3).terms (rows (menu 3).source) = true := by decide +kernel
#time theorem row03 : Pass (pick 3) change (all 3) := by decide +kernel
#print axioms row03
end Thomson.EarlyJet.Price74
