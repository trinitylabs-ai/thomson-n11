import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger22 : tracks (all 22) (ledger 22) := by decide +kernel
#time theorem packet22 : align (all 22).terms (rows (menu 22).source) = true := by decide +kernel
#time theorem row22 : Pass (pick 22) change (all 22) := by decide +kernel
#time theorem ledger23 : tracks (all 23) (ledger 23) := by decide +kernel
#time theorem packet23 : align (all 23).terms (rows (menu 23).source) = true := by decide +kernel
#time theorem row23 : Pass (pick 23) change (all 23) := by decide +kernel
#time theorem ledger24 : tracks (all 24) (ledger 24) := by decide +kernel
#time theorem packet24 : align (all 24).terms (rows (menu 24).source) = true := by decide +kernel
#time theorem row24 : Pass (pick 24) change (all 24) := by decide +kernel
#print axioms row24
end Thomson.EarlyJet.Price74
