import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger10 : tracks (all 10) (ledger 10) := by decide +kernel
#time theorem packet10 : align (all 10).terms (rows (menu 10).source) = true := by decide +kernel
#time theorem row10 : Pass (pick 10) change (all 10) := by decide +kernel
#time theorem ledger11 : tracks (all 11) (ledger 11) := by decide +kernel
#time theorem packet11 : align (all 11).terms (rows (menu 11).source) = true := by decide +kernel
#time theorem row11 : Pass (pick 11) change (all 11) := by decide +kernel
#time theorem ledger12 : tracks (all 12) (ledger 12) := by decide +kernel
#time theorem packet12 : align (all 12).terms (rows (menu 12).source) = true := by decide +kernel
#time theorem row12 : Pass (pick 12) change (all 12) := by decide +kernel
#print axioms row12
end Thomson.EarlyJet.Price74
