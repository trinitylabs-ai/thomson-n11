import PrismFee1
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
theorem col0x1 : Share 1 false (B0.cols_1_0_395.map (bar B0.base)) B0.mass_1_0_395 :=
  share B0.ok B0.pass1 B0.proved_1_0_395
theorem col1x1 : Share 1 false (B1.cols_1_0_385.map (bar B1.base)) B1.mass_1_0_385 :=
  share B1.ok B1.pass1 B1.proved_1_0_385
theorem col2x1 : Share 1 false (B2.cols_1_0_385.map (bar B2.base)) B2.mass_1_0_385 :=
  share B2.ok B2.pass1 B2.proved_1_0_385
theorem col3x1 : Share 1 false (B3.cols_1_0_374.map (bar B3.base)) B3.mass_1_0_374 :=
  share B3.ok B3.pass1 B3.proved_1_0_374
theorem col4x1 : Share 1 true (B4.cols_1_0_60.map (bar B4.base)) B4.mass_1_0_60 :=
  share B4.ok B4.pass1 B4.proved_1_0_60
theorem col5x1 : Share 1 true (B5.cols_1_0_50.map (bar B5.base)) B5.mass_1_0_50 :=
  share B5.ok B5.pass1 B5.proved_1_0_50
theorem col6x1 : Share 1 true (B6.cols_1_0_50.map (bar B6.base)) B6.mass_1_0_50 :=
  share B6.ok B6.pass1 B6.proved_1_0_50
theorem col7x1 : Share 1 true (B7.cols_1_0_49.map (bar B7.base)) B7.mass_1_0_49 :=
  share B7.ok B7.pass1 B7.proved_1_0_49
noncomputable def outerL1 := ((B0.cols_1_0_395.map (bar B0.base))++(B1.cols_1_0_385.map (bar B1.base)))++((B2.cols_1_0_385.map (bar B2.base))++(B3.cols_1_0_374.map (bar B3.base)))
theorem outerS1 : Share 1 false outerL1 (close4 B0.mass_1_0_395 B1.mass_1_0_385 B2.mass_1_0_385 B3.mass_1_0_374) :=
  assemble4 col0x1 col1x1 col2x1 col3x1
noncomputable def innerL1 := ((B4.cols_1_0_60.map (bar B4.base))++(B5.cols_1_0_50.map (bar B5.base)))++((B6.cols_1_0_50.map (bar B6.base))++(B7.cols_1_0_49.map (bar B7.base)))
theorem innerS1 : Share 1 true innerL1 (close4 B4.mass_1_0_60 B5.mass_1_0_50 B6.mass_1_0_50 B7.mass_1_0_49) :=
  assemble4 col4x1 col5x1 col6x1 col7x1
theorem accepted1 : Tested ⟨outerL1,innerL1⟩ 1 :=
  applyInvoice invoice1 outerS1 innerS1 check1
#print axioms accepted1
end
end Thomson.Prism.Route
