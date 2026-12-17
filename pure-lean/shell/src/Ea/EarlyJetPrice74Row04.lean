import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger04 : tracks (all 4) (ledger 4) := by decide +kernel
#time theorem packet04 : align (all 4).terms (rows (menu 4).source) = true := by decide +kernel
#time theorem row04 : Pass (pick 4) change (all 4) := by decide +kernel
#time theorem ledger05 : tracks (all 5) (ledger 5) := by decide +kernel
#time theorem packet05 : align (all 5).terms (rows (menu 5).source) = true := by decide +kernel
#time theorem row05 : Pass (pick 5) change (all 5) := by decide +kernel
#time theorem ledger06 : tracks (all 6) (ledger 6) := by decide +kernel
#time theorem packet06 : align (all 6).terms (rows (menu 6).source) = true := by decide +kernel
#time theorem row06 : Pass (pick 6) change (all 6) := by decide +kernel
#print axioms row06
end Thomson.EarlyJet.Price74
