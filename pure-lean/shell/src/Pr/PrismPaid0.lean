import PrismFee0
import PrismSeal
import PrismLayoutTest0
import PrismLayoutTest1
import PrismLayoutTest2
import PrismLayoutTest3
import PrismLayoutTest4
import PrismLayoutTest5
import PrismLayoutTest6
import PrismLayoutTest7
namespace Thomson.Prism.Route
open Fold.U
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
theorem col0x0 : Share 0 false (B0.cols_0_0_395.map (bar B0.base)) B0.mass_0_0_395 :=
  share B0.ok B0.pass0 B0.proved_0_0_395
theorem col1x0 : Share 0 false (B1.cols_0_0_385.map (bar B1.base)) B1.mass_0_0_385 :=
  share B1.ok B1.pass0 B1.proved_0_0_385
theorem col2x0 : Share 0 false (B2.cols_0_0_385.map (bar B2.base)) B2.mass_0_0_385 :=
  share B2.ok B2.pass0 B2.proved_0_0_385
theorem col3x0 : Share 0 false (B3.cols_0_0_374.map (bar B3.base)) B3.mass_0_0_374 :=
  share B3.ok B3.pass0 B3.proved_0_0_374
theorem col4x0 : Share 0 true (B4.cols_0_0_60.map (bar B4.base)) B4.mass_0_0_60 :=
  share B4.ok B4.pass0 B4.proved_0_0_60
theorem col5x0 : Share 0 true (B5.cols_0_0_50.map (bar B5.base)) B5.mass_0_0_50 :=
  share B5.ok B5.pass0 B5.proved_0_0_50
theorem col6x0 : Share 0 true (B6.cols_0_0_50.map (bar B6.base)) B6.mass_0_0_50 :=
  share B6.ok B6.pass0 B6.proved_0_0_50
theorem col7x0 : Share 0 true (B7.cols_0_0_49.map (bar B7.base)) B7.mass_0_0_49 :=
  share B7.ok B7.pass0 B7.proved_0_0_49
noncomputable def outerL0 := ((B0.cols_0_0_395.map (bar B0.base))++(B1.cols_0_0_385.map (bar B1.base)))++((B2.cols_0_0_385.map (bar B2.base))++(B3.cols_0_0_374.map (bar B3.base)))
theorem outerS0 : Share 0 false outerL0 (close4 B0.mass_0_0_395 B1.mass_0_0_385 B2.mass_0_0_385 B3.mass_0_0_374) :=
  assemble4 col0x0 col1x0 col2x0 col3x0
noncomputable def innerL0 := ((B4.cols_0_0_60.map (bar B4.base))++(B5.cols_0_0_50.map (bar B5.base)))++((B6.cols_0_0_50.map (bar B6.base))++(B7.cols_0_0_49.map (bar B7.base)))
theorem innerS0 : Share 0 true innerL0 (close4 B4.mass_0_0_60 B5.mass_0_0_50 B6.mass_0_0_50 B7.mass_0_0_49) :=
  assemble4 col4x0 col5x0 col6x0 col7x0
theorem accepted0 : Tested ⟨outerL0,innerL0⟩ 0 :=
  applyInvoice invoice0 outerS0 innerS0 check0
#print axioms accepted0
end
end Thomson.Prism.Route
