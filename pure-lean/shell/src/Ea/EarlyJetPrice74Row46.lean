import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger46 : tracks (all 46) (ledger 46) := by decide +kernel
#time theorem packet46 : align (all 46).terms (rows (menu 46).source) = true := by decide +kernel
#time theorem row46 : Pass (pick 46) change (all 46) := by decide +kernel
#time theorem ledger47 : tracks (all 47) (ledger 47) := by decide +kernel
#time theorem packet47 : align (all 47).terms (rows (menu 47).source) = true := by decide +kernel
#time theorem row47 : Pass (pick 47) change (all 47) := by decide +kernel
#time theorem ledger48 : tracks (all 48) (ledger 48) := by decide +kernel
#time theorem packet48 : align (all 48).terms (rows (menu 48).source) = true := by decide +kernel
#time theorem row48 : Pass (pick 48) change (all 48) := by decide +kernel
#print axioms row48
end Thomson.EarlyJet.Price74
