import PrismFee2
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
theorem col0x2 : Share 2 false (B0.cols_2_0_395.map (bar B0.base)) B0.mass_2_0_395 :=
  share B0.ok B0.pass2 B0.proved_2_0_395
theorem col1x2 : Share 2 false (B1.cols_2_0_385.map (bar B1.base)) B1.mass_2_0_385 :=
  share B1.ok B1.pass2 B1.proved_2_0_385
theorem col2x2 : Share 2 false (B2.cols_2_0_385.map (bar B2.base)) B2.mass_2_0_385 :=
  share B2.ok B2.pass2 B2.proved_2_0_385
theorem col3x2 : Share 2 false (B3.cols_2_0_374.map (bar B3.base)) B3.mass_2_0_374 :=
  share B3.ok B3.pass2 B3.proved_2_0_374
theorem col4x2 : Share 2 true (B4.cols_2_0_60.map (bar B4.base)) B4.mass_2_0_60 :=
  share B4.ok B4.pass2 B4.proved_2_0_60
theorem col5x2 : Share 2 true (B5.cols_2_0_50.map (bar B5.base)) B5.mass_2_0_50 :=
  share B5.ok B5.pass2 B5.proved_2_0_50
theorem col6x2 : Share 2 true (B6.cols_2_0_50.map (bar B6.base)) B6.mass_2_0_50 :=
  share B6.ok B6.pass2 B6.proved_2_0_50
theorem col7x2 : Share 2 true (B7.cols_2_0_49.map (bar B7.base)) B7.mass_2_0_49 :=
  share B7.ok B7.pass2 B7.proved_2_0_49
noncomputable def outerL2 := ((B0.cols_2_0_395.map (bar B0.base))++(B1.cols_2_0_385.map (bar B1.base)))++((B2.cols_2_0_385.map (bar B2.base))++(B3.cols_2_0_374.map (bar B3.base)))
theorem outerS2 : Share 2 false outerL2 (close4 B0.mass_2_0_395 B1.mass_2_0_385 B2.mass_2_0_385 B3.mass_2_0_374) :=
  assemble4 col0x2 col1x2 col2x2 col3x2
noncomputable def innerL2 := ((B4.cols_2_0_60.map (bar B4.base))++(B5.cols_2_0_50.map (bar B5.base)))++((B6.cols_2_0_50.map (bar B6.base))++(B7.cols_2_0_49.map (bar B7.base)))
theorem innerS2 : Share 2 true innerL2 (close4 B4.mass_2_0_60 B5.mass_2_0_50 B6.mass_2_0_50 B7.mass_2_0_49) :=
  assemble4 col4x2 col5x2 col6x2 col7x2
theorem accepted2 : Tested ⟨outerL2,innerL2⟩ 2 :=
  applyInvoice invoice2 outerS2 innerS2 check2
#print axioms accepted2
end
end Thomson.Prism.Route
