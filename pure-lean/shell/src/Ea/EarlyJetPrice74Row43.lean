import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger43 : tracks (all 43) (ledger 43) := by decide +kernel
#time theorem packet43 : align (all 43).terms (rows (menu 43).source) = true := by decide +kernel
#time theorem row43 : Pass (pick 43) change (all 43) := by decide +kernel
#time theorem ledger44 : tracks (all 44) (ledger 44) := by decide +kernel
#time theorem packet44 : align (all 44).terms (rows (menu 44).source) = true := by decide +kernel
#time theorem row44 : Pass (pick 44) change (all 44) := by decide +kernel
#time theorem ledger45 : tracks (all 45) (ledger 45) := by decide +kernel
#time theorem packet45 : align (all 45).terms (rows (menu 45).source) = true := by decide +kernel
#time theorem row45 : Pass (pick 45) change (all 45) := by decide +kernel
#print axioms row45
end Thomson.EarlyJet.Price74
