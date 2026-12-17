import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger31 : tracks (all 31) (ledger 31) := by decide +kernel
#time theorem packet31 : align (all 31).terms (rows (menu 31).source) = true := by decide +kernel
#time theorem row31 : Pass (pick 31) change (all 31) := by decide +kernel
#time theorem ledger32 : tracks (all 32) (ledger 32) := by decide +kernel
#time theorem packet32 : align (all 32).terms (rows (menu 32).source) = true := by decide +kernel
#time theorem row32 : Pass (pick 32) change (all 32) := by decide +kernel
#time theorem ledger33 : tracks (all 33) (ledger 33) := by decide +kernel
#time theorem packet33 : align (all 33).terms (rows (menu 33).source) = true := by decide +kernel
#time theorem row33 : Pass (pick 33) change (all 33) := by decide +kernel
#print axioms row33
end Thomson.EarlyJet.Price74
