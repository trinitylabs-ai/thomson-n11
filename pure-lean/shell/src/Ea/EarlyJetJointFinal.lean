import EarlyJetJointBridge
import EarlyJetJointReady

namespace Thomson.EarlyJet.Kro.Joint
open Thomson.DelaunayHandoff

theorem globalprice : Collar.GlobalPrice (localFee Tables.get) :=
  price_of_matrix Bank.complete Bank.level2 Bank.level3 Bank.level4

/-- The actual physical RootCover annulus requires no external certificate. -/
theorem band : RootCover.Band (7/200) (11/50) := Collar.band _ localprices globalprice

/-- Complete physical closure of the first root band. -/
theorem early : RootCover.Band (1/10^4) (11/50) := early_of_global globalprice

end Thomson.EarlyJet.Kro.Joint
#print axioms Thomson.EarlyJet.Kro.Joint.globalprice
#print axioms Thomson.EarlyJet.Kro.Joint.band
#print axioms Thomson.EarlyJet.Kro.Joint.early
