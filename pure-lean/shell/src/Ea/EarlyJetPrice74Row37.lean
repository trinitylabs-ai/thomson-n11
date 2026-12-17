import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger37 : tracks (all 37) (ledger 37) := by decide +kernel
#time theorem packet37 : align (all 37).terms (rows (menu 37).source) = true := by decide +kernel
#time theorem row37 : Pass (pick 37) change (all 37) := by decide +kernel
#time theorem ledger38 : tracks (all 38) (ledger 38) := by decide +kernel
#time theorem packet38 : align (all 38).terms (rows (menu 38).source) = true := by decide +kernel
#time theorem row38 : Pass (pick 38) change (all 38) := by decide +kernel
#time theorem ledger39 : tracks (all 39) (ledger 39) := by decide +kernel
#time theorem packet39 : align (all 39).terms (rows (menu 39).source) = true := by decide +kernel
#time theorem row39 : Pass (pick 39) change (all 39) := by decide +kernel
#print axioms row39
end Thomson.EarlyJet.Price74
