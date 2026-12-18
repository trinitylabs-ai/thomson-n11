import ColdInvoiceC7AF0N42
import ColdInvoiceC7AF42N42
import ColdInvoiceC7AF84N42
import ColdInvoiceC7AF126N42
import ColdInvoiceC7AF168N42
import ColdInvoiceC7AF210N42
import ColdInvoiceC7AF252N42
import ColdInvoiceC7AF294N42
import ColdInvoiceC7AF336N42
import ColdInvoiceC7AF378N42
import ColdInvoiceC7AF420N42
import ColdInvoiceC7AF462N42
import ColdInvoiceC7AF504N42
import ColdInvoiceC7AF546N42
import ColdInvoiceC7AF588N42
import ColdInvoiceC7AF630N42
import ColdInvoiceC7AF672N42
import ColdInvoiceC7AF714N42
import ColdInvoiceC7AF756N42
import ColdInvoiceC7AF798N42
import ColdInvoiceC7AF840N42
import ColdInvoiceC7AF882N42
import ColdInvoiceC7AF924N42
import ColdInvoiceC7AF966N42
import ColdInvoiceC7AF1008N42
import ColdInvoiceC7AF1050N42
import ColdInvoiceC7AF1092N42
import ColdInvoiceC7AF1134N42
import ColdInvoiceC7AF1176N42
import ColdInvoiceC7AF1218N42
import ColdInvoiceC7AF1260N37
namespace Thomson.DigitRoute.Compact.Cold.U7A
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
noncomputable def zM42to126 : Triple := subtotal 240 Staging.D8.arms C7AF42N42.r C7AF84N42.r
theorem mM42to126 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM42to126 := Invoice.join (C7AF42N42.ok kLite) (C7AF84N42.ok kLite)
noncomputable def zM0to126 : Triple := subtotal 240 Staging.D8.arms C7AF0N42.r zM42to126
theorem mM0to126 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 126 zM0to126 := Invoice.join (C7AF0N42.ok kLite) (mM42to126 kLite)
noncomputable def zM126to210 : Triple := subtotal 240 Staging.D8.arms C7AF126N42.r C7AF168N42.r
theorem mM126to210 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM126to210 := Invoice.join (C7AF126N42.ok kLite) (C7AF168N42.ok kLite)
noncomputable def zM210to294 : Triple := subtotal 240 Staging.D8.arms C7AF210N42.r C7AF252N42.r
theorem mM210to294 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM210to294 := Invoice.join (C7AF210N42.ok kLite) (C7AF252N42.ok kLite)
noncomputable def zM126to294 : Triple := subtotal 240 Staging.D8.arms zM126to210 zM210to294
theorem mM126to294 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 168 zM126to294 := Invoice.join (mM126to210 kLite) (mM210to294 kLite)
noncomputable def zM0to294 : Triple := subtotal 240 Staging.D8.arms zM0to126 zM126to294
theorem mM0to294 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 294 zM0to294 := Invoice.join (mM0to126 kLite) (mM126to294 kLite)
noncomputable def zM294to378 : Triple := subtotal 240 Staging.D8.arms C7AF294N42.r C7AF336N42.r
theorem mM294to378 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM294to378 := Invoice.join (C7AF294N42.ok kLite) (C7AF336N42.ok kLite)
noncomputable def zM378to462 : Triple := subtotal 240 Staging.D8.arms C7AF378N42.r C7AF420N42.r
theorem mM378to462 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM378to462 := Invoice.join (C7AF378N42.ok kLite) (C7AF420N42.ok kLite)
noncomputable def zM294to462 : Triple := subtotal 240 Staging.D8.arms zM294to378 zM378to462
theorem mM294to462 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 168 zM294to462 := Invoice.join (mM294to378 kLite) (mM378to462 kLite)
noncomputable def zM462to546 : Triple := subtotal 240 Staging.D8.arms C7AF462N42.r C7AF504N42.r
theorem mM462to546 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM462to546 := Invoice.join (C7AF462N42.ok kLite) (C7AF504N42.ok kLite)
noncomputable def zM546to630 : Triple := subtotal 240 Staging.D8.arms C7AF546N42.r C7AF588N42.r
theorem mM546to630 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM546to630 := Invoice.join (C7AF546N42.ok kLite) (C7AF588N42.ok kLite)
noncomputable def zM462to630 : Triple := subtotal 240 Staging.D8.arms zM462to546 zM546to630
theorem mM462to630 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 168 zM462to630 := Invoice.join (mM462to546 kLite) (mM546to630 kLite)
noncomputable def zM294to630 : Triple := subtotal 240 Staging.D8.arms zM294to462 zM462to630
theorem mM294to630 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 336 zM294to630 := Invoice.join (mM294to462 kLite) (mM462to630 kLite)
noncomputable def zM0to630 : Triple := subtotal 240 Staging.D8.arms zM0to294 zM294to630
theorem mM0to630 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 630 zM0to630 := Invoice.join (mM0to294 kLite) (mM294to630 kLite)
noncomputable def zM630to714 : Triple := subtotal 240 Staging.D8.arms C7AF630N42.r C7AF672N42.r
theorem mM630to714 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM630to714 := Invoice.join (C7AF630N42.ok kLite) (C7AF672N42.ok kLite)
noncomputable def zM714to798 : Triple := subtotal 240 Staging.D8.arms C7AF714N42.r C7AF756N42.r
theorem mM714to798 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM714to798 := Invoice.join (C7AF714N42.ok kLite) (C7AF756N42.ok kLite)
noncomputable def zM630to798 : Triple := subtotal 240 Staging.D8.arms zM630to714 zM714to798
theorem mM630to798 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 168 zM630to798 := Invoice.join (mM630to714 kLite) (mM714to798 kLite)
noncomputable def zM798to882 : Triple := subtotal 240 Staging.D8.arms C7AF798N42.r C7AF840N42.r
theorem mM798to882 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM798to882 := Invoice.join (C7AF798N42.ok kLite) (C7AF840N42.ok kLite)
noncomputable def zM882to966 : Triple := subtotal 240 Staging.D8.arms C7AF882N42.r C7AF924N42.r
theorem mM882to966 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM882to966 := Invoice.join (C7AF882N42.ok kLite) (C7AF924N42.ok kLite)
noncomputable def zM798to966 : Triple := subtotal 240 Staging.D8.arms zM798to882 zM882to966
theorem mM798to966 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 168 zM798to966 := Invoice.join (mM798to882 kLite) (mM882to966 kLite)
noncomputable def zM630to966 : Triple := subtotal 240 Staging.D8.arms zM630to798 zM798to966
theorem mM630to966 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 336 zM630to966 := Invoice.join (mM630to798 kLite) (mM798to966 kLite)
noncomputable def zM966to1050 : Triple := subtotal 240 Staging.D8.arms C7AF966N42.r C7AF1008N42.r
theorem mM966to1050 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM966to1050 := Invoice.join (C7AF966N42.ok kLite) (C7AF1008N42.ok kLite)
noncomputable def zM1050to1134 : Triple := subtotal 240 Staging.D8.arms C7AF1050N42.r C7AF1092N42.r
theorem mM1050to1134 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM1050to1134 := Invoice.join (C7AF1050N42.ok kLite) (C7AF1092N42.ok kLite)
noncomputable def zM966to1134 : Triple := subtotal 240 Staging.D8.arms zM966to1050 zM1050to1134
theorem mM966to1134 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 168 zM966to1134 := Invoice.join (mM966to1050 kLite) (mM1050to1134 kLite)
noncomputable def zM1134to1218 : Triple := subtotal 240 Staging.D8.arms C7AF1134N42.r C7AF1176N42.r
theorem mM1134to1218 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 84 zM1134to1218 := Invoice.join (C7AF1134N42.ok kLite) (C7AF1176N42.ok kLite)
noncomputable def zM1218to1297 : Triple := subtotal 240 Staging.D8.arms C7AF1218N42.r C7AF1260N37.r
theorem mM1218to1297 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 79 zM1218to1297 := Invoice.join (C7AF1218N42.ok kLite) (C7AF1260N37.ok kLite)
noncomputable def zM1134to1297 : Triple := subtotal 240 Staging.D8.arms zM1134to1218 zM1218to1297
theorem mM1134to1297 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 163 zM1134to1297 := Invoice.join (mM1134to1218 kLite) (mM1218to1297 kLite)
noncomputable def zM966to1297 : Triple := subtotal 240 Staging.D8.arms zM966to1134 zM1134to1297
theorem mM966to1297 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 331 zM966to1297 := Invoice.join (mM966to1134 kLite) (mM1134to1297 kLite)
noncomputable def zM630to1297 : Triple := subtotal 240 Staging.D8.arms zM630to966 zM966to1297
theorem mM630to1297 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 667 zM630to1297 := Invoice.join (mM630to966 kLite) (mM966to1297 kLite)
noncomputable def zM0to1297 : Triple := subtotal 240 Staging.D8.arms zM0to630 zM630to1297
theorem mM0to1297 (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 1297 zM0to1297 := Invoice.join (mM0to630 kLite) (mM630to1297 kLite)
noncomputable def out := zM0to1297
theorem ok (kLite : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 1297 out := (mM0to1297 kLite)
#print axioms ok
end
end Thomson.DigitRoute.Compact.Cold.U7A
