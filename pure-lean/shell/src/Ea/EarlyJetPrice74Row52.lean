import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger52 : tracks (all 52) (ledger 52) := by decide +kernel
#time theorem packet52 : align (all 52).terms (rows (menu 52).source) = true := by decide +kernel
#time theorem row52 : Pass (pick 52) change (all 52) := by decide +kernel
#time theorem ledger53 : tracks (all 53) (ledger 53) := by decide +kernel
#time theorem packet53 : align (all 53).terms (rows (menu 53).source) = true := by decide +kernel
#time theorem row53 : Pass (pick 53) change (all 53) := by decide +kernel
#time theorem ledger54 : tracks (all 54) (ledger 54) := by decide +kernel
#time theorem packet54 : align (all 54).terms (rows (menu 54).source) = true := by decide +kernel
#time theorem row54 : Pass (pick 54) change (all 54) := by decide +kernel
#print axioms row54
end Thomson.EarlyJet.Price74
