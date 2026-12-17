import EarlyJetJointF
import EarlyJetJointTable
namespace Thomson.EarlyJet.Kro.Joint.Bank
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000
def blocks := aux Tables.get Joint.get Packed.data ++ bonus F
theorem correct : valid blocks := by decide +kernel
end Thomson.EarlyJet.Kro.Joint.Bank
