import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger19 : tracks (all 19) (ledger 19) := by decide +kernel
#time theorem packet19 : align (all 19).terms (rows (menu 19).source) = true := by decide +kernel
#time theorem row19 : Pass (pick 19) change (all 19) := by decide +kernel
#time theorem ledger20 : tracks (all 20) (ledger 20) := by decide +kernel
#time theorem packet20 : align (all 20).terms (rows (menu 20).source) = true := by decide +kernel
#time theorem row20 : Pass (pick 20) change (all 20) := by decide +kernel
#time theorem ledger21 : tracks (all 21) (ledger 21) := by decide +kernel
#time theorem packet21 : align (all 21).terms (rows (menu 21).source) = true := by decide +kernel
#time theorem row21 : Pass (pick 21) change (all 21) := by decide +kernel
#print axioms row21
end Thomson.EarlyJet.Price74
