import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger34 : tracks (all 34) (ledger 34) := by decide +kernel
#time theorem packet34 : align (all 34).terms (rows (menu 34).source) = true := by decide +kernel
#time theorem row34 : Pass (pick 34) change (all 34) := by decide +kernel
#time theorem ledger35 : tracks (all 35) (ledger 35) := by decide +kernel
#time theorem packet35 : align (all 35).terms (rows (menu 35).source) = true := by decide +kernel
#time theorem row35 : Pass (pick 35) change (all 35) := by decide +kernel
#time theorem ledger36 : tracks (all 36) (ledger 36) := by decide +kernel
#time theorem packet36 : align (all 36).terms (rows (menu 36).source) = true := by decide +kernel
#time theorem row36 : Pass (pick 36) change (all 36) := by decide +kernel
#print axioms row36
end Thomson.EarlyJet.Price74
