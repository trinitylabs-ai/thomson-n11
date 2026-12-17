import EarlyJetPrice74Data
import EarlyJetPrice74Book
import ShellPhysicalKLMenuData
import ParityInputs
namespace Thomson.EarlyJet.Price74
open Frame33.KL Frame33.Parity PackedShell.Stencil
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option Elab.async false
#time theorem ledger00 : tracks (all 0) (ledger 0) := by decide +kernel
#time theorem packet00 : align (all 0).terms (rows (menu 0).source) = true := by decide +kernel
#time theorem row00 : Pass (pick 0) change (all 0) := by decide +kernel
#print axioms row00
end Thomson.EarlyJet.Price74
