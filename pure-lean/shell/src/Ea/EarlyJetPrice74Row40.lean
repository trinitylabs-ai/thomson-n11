import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger40 : tracks (all 40) (ledger 40) := by decide +kernel
#time theorem packet40 : align (all 40).terms (rows (menu 40).source) = true := by decide +kernel
#time theorem row40 : Pass (pick 40) change (all 40) := by decide +kernel
#time theorem ledger41 : tracks (all 41) (ledger 41) := by decide +kernel
#time theorem packet41 : align (all 41).terms (rows (menu 41).source) = true := by decide +kernel
#time theorem row41 : Pass (pick 41) change (all 41) := by decide +kernel
#time theorem ledger42 : tracks (all 42) (ledger 42) := by decide +kernel
#time theorem packet42 : align (all 42).terms (rows (menu 42).source) = true := by decide +kernel
#time theorem row42 : Pass (pick 42) change (all 42) := by decide +kernel
#print axioms row42
end Thomson.EarlyJet.Price74
