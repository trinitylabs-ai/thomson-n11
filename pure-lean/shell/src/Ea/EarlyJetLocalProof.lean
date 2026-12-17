import EarlyJetLocalChart
import EarlyJetLocalTable
namespace Thomson.EarlyJet.Kro
theorem localprices : Collar.LocalPrices (localFee Tables.get) :=
  localPrices Tables.get Tables.tested

theorem early_of_global
    (g : Collar.GlobalPrice (localFee Tables.get)) :
    Thomson.DelaunayHandoff.RootCover.Band (1/10^4) (11/50) :=
  Collar.early _ localprices g
end Thomson.EarlyJet.Kro
#print axioms Thomson.EarlyJet.Kro.localprices
#print axioms Thomson.EarlyJet.Kro.early_of_global
