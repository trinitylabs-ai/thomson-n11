import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger13 : tracks (all 13) (ledger 13) := by decide +kernel
#time theorem packet13 : align (all 13).terms (rows (menu 13).source) = true := by decide +kernel
#time theorem row13 : Pass (pick 13) change (all 13) := by decide +kernel
#time theorem ledger14 : tracks (all 14) (ledger 14) := by decide +kernel
#time theorem packet14 : align (all 14).terms (rows (menu 14).source) = true := by decide +kernel
#time theorem row14 : Pass (pick 14) change (all 14) := by decide +kernel
#time theorem ledger15 : tracks (all 15) (ledger 15) := by decide +kernel
#time theorem packet15 : align (all 15).terms (rows (menu 15).source) = true := by decide +kernel
#time theorem row15 : Pass (pick 15) change (all 15) := by decide +kernel
#print axioms row15
end Thomson.EarlyJet.Price74
