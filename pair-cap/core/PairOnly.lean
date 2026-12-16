import CapWaveDone
import BatchPairU8
import BatchPairU9
import BatchPairU10
import BatchPairU11
import BatchPairU12
import PairModelRouteD6
import PairModelRouteD7
import PairModelRouteD8
import PairModelRouteD9
import PairModelRouteD10
import PairModelRouteD11
import PairModelRouteD12
namespace Thomson.Radix.PairPaid
open Thomson.DelaunayHandoff
theorem allRows : CapWaveDone.Outstanding where
  row6F := fun h => Thomson.DigitRoute.Close6.physical h.unit _
  row7F := fun h => Thomson.DigitRoute.Close7.physical h.unit _
  row8F := fun h => Thomson.DigitRoute.Close8.physical h.unit _
  row8B := fun h => Kron.J8Base.nonneg h
  row8T := fun h => Kron.J8Triangle.nonneg h
  row8S := fun h => Kron.J8Strong.nonneg h
  row9F := fun h => Thomson.DigitRoute.Close9.physical h.unit _
  row9B := fun h => Kron.J9Base.nonneg h
  row9T := fun h => Kron.J9Triangle.nonneg h
  row9S := fun h => Kron.J9Strong.nonneg h
  row10F := fun h => Thomson.DigitRoute.Close10.physical h.unit _
  row10B := fun h => Kron.J10Base.nonneg h
  row10T := fun h => Kron.J10Triangle.nonneg h
  row10S := fun h => Kron.J10Strong.nonneg h
  row11F := fun h => Thomson.DigitRoute.Close11.physical h.unit _
  row11B := fun h => Kron.J11Base.nonneg h
  row11T := fun h => Kron.J11Triangle.nonneg h
  row11S := fun h => Kron.J11Strong.nonneg h
  row12F := fun h => Thomson.DigitRoute.Close12.physical h.unit _
  row12B := fun h => Kron.J12Base.nonneg h
  row12T := fun h => Kron.J12Triangle.nonneg h
  row12S := by intro p m e h; change (0 : ℝ) ≤ 0 / ((1 : ℕ) : ℝ); simp
theorem prices : CapChain.PhysicalPrices comparisonU := CapWaveDone.physical allRows
theorem pair_cap (p : Configuration 11) (hs : OnUnitSphere p) (hc : NoCollisions p)
    (st : Stationary p) (hu : energy p ≤ comparisonU) :
    ∀ i j : Fin 11, i < j → dot (p i) (p j) < (5667263 / 10000000 : ℝ) :=
  CapChain.pair_cap_of_stationary prices p hs hc st hu
end Thomson.Radix.PairPaid
#check Thomson.Radix.PairPaid.prices
#print axioms Thomson.Radix.PairPaid.prices
#check Thomson.Radix.PairPaid.pair_cap
#print axioms Thomson.Radix.PairPaid.pair_cap
