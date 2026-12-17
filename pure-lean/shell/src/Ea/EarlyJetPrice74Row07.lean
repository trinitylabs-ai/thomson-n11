import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger07 : tracks (all 7) (ledger 7) := by decide +kernel
#time theorem packet07 : align (all 7).terms (rows (menu 7).source) = true := by decide +kernel
#time theorem row07 : Pass (pick 7) change (all 7) := by decide +kernel
#time theorem ledger08 : tracks (all 8) (ledger 8) := by decide +kernel
#time theorem packet08 : align (all 8).terms (rows (menu 8).source) = true := by decide +kernel
#time theorem row08 : Pass (pick 8) change (all 8) := by decide +kernel
#time theorem ledger09 : tracks (all 9) (ledger 9) := by decide +kernel
#time theorem packet09 : align (all 9).terms (rows (menu 9).source) = true := by decide +kernel
#time theorem row09 : Pass (pick 9) change (all 9) := by decide +kernel
#print axioms row09
end Thomson.EarlyJet.Price74
