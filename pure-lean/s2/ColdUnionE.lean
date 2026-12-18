import ColdInvoiceC7EF0N42
import ColdInvoiceC7EF42N42
import ColdInvoiceC7EF84N42
import ColdInvoiceC7EF126N42
import ColdInvoiceC7EF168N42
import ColdInvoiceC7EF210N42
import ColdInvoiceC7EF252N42
import ColdInvoiceC7EF294N42
import ColdInvoiceC7EF336N42
import ColdInvoiceC7EF378N42
import ColdInvoiceC7EF420N42
import ColdInvoiceC7EF462N42
import ColdInvoiceC7EF504N42
import ColdInvoiceC7EF546N42
import ColdInvoiceC7EF588N42
import ColdInvoiceC7EF630N42
import ColdInvoiceC7EF672N42
import ColdInvoiceC7EF714N42
import ColdInvoiceC7EF756N42
import ColdInvoiceC7EF798N42
import ColdInvoiceC7EF840N42
import ColdInvoiceC7EF882N42
import ColdInvoiceC7EF924N42
import ColdInvoiceC7EF966N42
import ColdInvoiceC7EF1008N42
import ColdInvoiceC7EF1050N42
import ColdInvoiceC7EF1092N42
import ColdInvoiceC7EF1134N42
import ColdInvoiceC7EF1176N42
import ColdInvoiceC7EF1218N42
import ColdInvoiceC7EF1260N42
import ColdInvoiceC7EF1302N42
import ColdInvoiceC7EF1344N42
import ColdInvoiceC7EF1386N42
import ColdInvoiceC7EF1428N42
import ColdInvoiceC7EF1470N42
import ColdInvoiceC7EF1512N42
import ColdInvoiceC7EF1554N42
import ColdInvoiceC7EF1596N42
import ColdInvoiceC7EF1638N42
import ColdInvoiceC7EF1680N36
namespace Thomson.DigitRoute.Compact.Cold.U7E
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
noncomputable def zM0to84 : Triple := subtotal 240 Staging.D7.arms C7EF0N42.r C7EF42N42.r
theorem mM0to84 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM0to84 := Invoice.join (C7EF0N42.ok kLite) (C7EF42N42.ok kLite)
noncomputable def zM126to210 : Triple := subtotal 240 Staging.D7.arms C7EF126N42.r C7EF168N42.r
theorem mM126to210 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM126to210 := Invoice.join (C7EF126N42.ok kLite) (C7EF168N42.ok kLite)
noncomputable def zM84to210 : Triple := subtotal 240 Staging.D7.arms C7EF84N42.r zM126to210
theorem mM84to210 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM84to210 := Invoice.join (C7EF84N42.ok kLite) (mM126to210 kLite)
noncomputable def zM0to210 : Triple := subtotal 240 Staging.D7.arms zM0to84 zM84to210
theorem mM0to210 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM0to210 := Invoice.join (mM0to84 kLite) (mM84to210 kLite)
noncomputable def zM210to294 : Triple := subtotal 240 Staging.D7.arms C7EF210N42.r C7EF252N42.r
theorem mM210to294 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM210to294 := Invoice.join (C7EF210N42.ok kLite) (C7EF252N42.ok kLite)
noncomputable def zM336to420 : Triple := subtotal 240 Staging.D7.arms C7EF336N42.r C7EF378N42.r
theorem mM336to420 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM336to420 := Invoice.join (C7EF336N42.ok kLite) (C7EF378N42.ok kLite)
noncomputable def zM294to420 : Triple := subtotal 240 Staging.D7.arms C7EF294N42.r zM336to420
theorem mM294to420 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM294to420 := Invoice.join (C7EF294N42.ok kLite) (mM336to420 kLite)
noncomputable def zM210to420 : Triple := subtotal 240 Staging.D7.arms zM210to294 zM294to420
theorem mM210to420 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM210to420 := Invoice.join (mM210to294 kLite) (mM294to420 kLite)
noncomputable def zM0to420 : Triple := subtotal 240 Staging.D7.arms zM0to210 zM210to420
theorem mM0to420 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 420 zM0to420 := Invoice.join (mM0to210 kLite) (mM210to420 kLite)
noncomputable def zM420to504 : Triple := subtotal 240 Staging.D7.arms C7EF420N42.r C7EF462N42.r
theorem mM420to504 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM420to504 := Invoice.join (C7EF420N42.ok kLite) (C7EF462N42.ok kLite)
noncomputable def zM546to630 : Triple := subtotal 240 Staging.D7.arms C7EF546N42.r C7EF588N42.r
theorem mM546to630 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM546to630 := Invoice.join (C7EF546N42.ok kLite) (C7EF588N42.ok kLite)
noncomputable def zM504to630 : Triple := subtotal 240 Staging.D7.arms C7EF504N42.r zM546to630
theorem mM504to630 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM504to630 := Invoice.join (C7EF504N42.ok kLite) (mM546to630 kLite)
noncomputable def zM420to630 : Triple := subtotal 240 Staging.D7.arms zM420to504 zM504to630
theorem mM420to630 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM420to630 := Invoice.join (mM420to504 kLite) (mM504to630 kLite)
noncomputable def zM630to714 : Triple := subtotal 240 Staging.D7.arms C7EF630N42.r C7EF672N42.r
theorem mM630to714 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM630to714 := Invoice.join (C7EF630N42.ok kLite) (C7EF672N42.ok kLite)
noncomputable def zM756to840 : Triple := subtotal 240 Staging.D7.arms C7EF756N42.r C7EF798N42.r
theorem mM756to840 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM756to840 := Invoice.join (C7EF756N42.ok kLite) (C7EF798N42.ok kLite)
noncomputable def zM714to840 : Triple := subtotal 240 Staging.D7.arms C7EF714N42.r zM756to840
theorem mM714to840 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM714to840 := Invoice.join (C7EF714N42.ok kLite) (mM756to840 kLite)
noncomputable def zM630to840 : Triple := subtotal 240 Staging.D7.arms zM630to714 zM714to840
theorem mM630to840 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM630to840 := Invoice.join (mM630to714 kLite) (mM714to840 kLite)
noncomputable def zM420to840 : Triple := subtotal 240 Staging.D7.arms zM420to630 zM630to840
theorem mM420to840 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 420 zM420to840 := Invoice.join (mM420to630 kLite) (mM630to840 kLite)
noncomputable def zM0to840 : Triple := subtotal 240 Staging.D7.arms zM0to420 zM420to840
theorem mM0to840 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 840 zM0to840 := Invoice.join (mM0to420 kLite) (mM420to840 kLite)
noncomputable def zM840to924 : Triple := subtotal 240 Staging.D7.arms C7EF840N42.r C7EF882N42.r
theorem mM840to924 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM840to924 := Invoice.join (C7EF840N42.ok kLite) (C7EF882N42.ok kLite)
noncomputable def zM966to1050 : Triple := subtotal 240 Staging.D7.arms C7EF966N42.r C7EF1008N42.r
theorem mM966to1050 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM966to1050 := Invoice.join (C7EF966N42.ok kLite) (C7EF1008N42.ok kLite)
noncomputable def zM924to1050 : Triple := subtotal 240 Staging.D7.arms C7EF924N42.r zM966to1050
theorem mM924to1050 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM924to1050 := Invoice.join (C7EF924N42.ok kLite) (mM966to1050 kLite)
noncomputable def zM840to1050 : Triple := subtotal 240 Staging.D7.arms zM840to924 zM924to1050
theorem mM840to1050 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM840to1050 := Invoice.join (mM840to924 kLite) (mM924to1050 kLite)
noncomputable def zM1050to1134 : Triple := subtotal 240 Staging.D7.arms C7EF1050N42.r C7EF1092N42.r
theorem mM1050to1134 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM1050to1134 := Invoice.join (C7EF1050N42.ok kLite) (C7EF1092N42.ok kLite)
noncomputable def zM1176to1260 : Triple := subtotal 240 Staging.D7.arms C7EF1176N42.r C7EF1218N42.r
theorem mM1176to1260 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM1176to1260 := Invoice.join (C7EF1176N42.ok kLite) (C7EF1218N42.ok kLite)
noncomputable def zM1134to1260 : Triple := subtotal 240 Staging.D7.arms C7EF1134N42.r zM1176to1260
theorem mM1134to1260 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM1134to1260 := Invoice.join (C7EF1134N42.ok kLite) (mM1176to1260 kLite)
noncomputable def zM1050to1260 : Triple := subtotal 240 Staging.D7.arms zM1050to1134 zM1134to1260
theorem mM1050to1260 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM1050to1260 := Invoice.join (mM1050to1134 kLite) (mM1134to1260 kLite)
noncomputable def zM840to1260 : Triple := subtotal 240 Staging.D7.arms zM840to1050 zM1050to1260
theorem mM840to1260 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 420 zM840to1260 := Invoice.join (mM840to1050 kLite) (mM1050to1260 kLite)
noncomputable def zM1260to1344 : Triple := subtotal 240 Staging.D7.arms C7EF1260N42.r C7EF1302N42.r
theorem mM1260to1344 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM1260to1344 := Invoice.join (C7EF1260N42.ok kLite) (C7EF1302N42.ok kLite)
noncomputable def zM1386to1470 : Triple := subtotal 240 Staging.D7.arms C7EF1386N42.r C7EF1428N42.r
theorem mM1386to1470 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM1386to1470 := Invoice.join (C7EF1386N42.ok kLite) (C7EF1428N42.ok kLite)
noncomputable def zM1344to1470 : Triple := subtotal 240 Staging.D7.arms C7EF1344N42.r zM1386to1470
theorem mM1344to1470 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM1344to1470 := Invoice.join (C7EF1344N42.ok kLite) (mM1386to1470 kLite)
noncomputable def zM1260to1470 : Triple := subtotal 240 Staging.D7.arms zM1260to1344 zM1344to1470
theorem mM1260to1470 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 210 zM1260to1470 := Invoice.join (mM1260to1344 kLite) (mM1344to1470 kLite)
noncomputable def zM1512to1596 : Triple := subtotal 240 Staging.D7.arms C7EF1512N42.r C7EF1554N42.r
theorem mM1512to1596 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 84 zM1512to1596 := Invoice.join (C7EF1512N42.ok kLite) (C7EF1554N42.ok kLite)
noncomputable def zM1470to1596 : Triple := subtotal 240 Staging.D7.arms C7EF1470N42.r zM1512to1596
theorem mM1470to1596 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 126 zM1470to1596 := Invoice.join (C7EF1470N42.ok kLite) (mM1512to1596 kLite)
noncomputable def zM1638to1716 : Triple := subtotal 240 Staging.D7.arms C7EF1638N42.r C7EF1680N36.r
theorem mM1638to1716 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 78 zM1638to1716 := Invoice.join (C7EF1638N42.ok kLite) (C7EF1680N36.ok kLite)
noncomputable def zM1596to1716 : Triple := subtotal 240 Staging.D7.arms C7EF1596N42.r zM1638to1716
theorem mM1596to1716 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 120 zM1596to1716 := Invoice.join (C7EF1596N42.ok kLite) (mM1638to1716 kLite)
noncomputable def zM1470to1716 : Triple := subtotal 240 Staging.D7.arms zM1470to1596 zM1596to1716
theorem mM1470to1716 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 246 zM1470to1716 := Invoice.join (mM1470to1596 kLite) (mM1596to1716 kLite)
noncomputable def zM1260to1716 : Triple := subtotal 240 Staging.D7.arms zM1260to1470 zM1470to1716
theorem mM1260to1716 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 456 zM1260to1716 := Invoice.join (mM1260to1470 kLite) (mM1470to1716 kLite)
noncomputable def zM840to1716 : Triple := subtotal 240 Staging.D7.arms zM840to1260 zM1260to1716
theorem mM840to1716 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 876 zM840to1716 := Invoice.join (mM840to1260 kLite) (mM1260to1716 kLite)
noncomputable def zM0to1716 : Triple := subtotal 240 Staging.D7.arms zM0to840 zM840to1716
theorem mM0to1716 (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 1716 zM0to1716 := Invoice.join (mM0to840 kLite) (mM840to1716 kLite)
noncomputable def out := zM0to1716
theorem ok (kLite : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 1716 out := (mM0to1716 kLite)
#print axioms ok
end
end Thomson.DigitRoute.Compact.Cold.U7E
