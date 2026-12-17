import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger16 : tracks (all 16) (ledger 16) := by decide +kernel
#time theorem packet16 : align (all 16).terms (rows (menu 16).source) = true := by decide +kernel
#time theorem row16 : Pass (pick 16) change (all 16) := by decide +kernel
#time theorem ledger17 : tracks (all 17) (ledger 17) := by decide +kernel
#time theorem packet17 : align (all 17).terms (rows (menu 17).source) = true := by decide +kernel
#time theorem row17 : Pass (pick 17) change (all 17) := by decide +kernel
#time theorem ledger18 : tracks (all 18) (ledger 18) := by decide +kernel
#time theorem packet18 : align (all 18).terms (rows (menu 18).source) = true := by decide +kernel
#time theorem row18 : Pass (pick 18) change (all 18) := by decide +kernel
#print axioms row18
end Thomson.EarlyJet.Price74
