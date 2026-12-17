import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger25 : tracks (all 25) (ledger 25) := by decide +kernel
#time theorem packet25 : align (all 25).terms (rows (menu 25).source) = true := by decide +kernel
#time theorem row25 : Pass (pick 25) change (all 25) := by decide +kernel
#time theorem ledger26 : tracks (all 26) (ledger 26) := by decide +kernel
#time theorem packet26 : align (all 26).terms (rows (menu 26).source) = true := by decide +kernel
#time theorem row26 : Pass (pick 26) change (all 26) := by decide +kernel
#time theorem ledger27 : tracks (all 27) (ledger 27) := by decide +kernel
#time theorem packet27 : align (all 27).terms (rows (menu 27).source) = true := by decide +kernel
#time theorem row27 : Pass (pick 27) change (all 27) := by decide +kernel
#print axioms row27
end Thomson.EarlyJet.Price74
