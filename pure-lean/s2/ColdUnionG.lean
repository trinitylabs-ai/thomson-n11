import ColdInvoiceC7GF0N42
import ColdInvoiceC7GF42N42
import ColdInvoiceC7GF84N42
import ColdInvoiceC7GF126N42
import ColdInvoiceC7GF168N42
import ColdInvoiceC7GF210N42
import ColdInvoiceC7GF252N42
import ColdInvoiceC7GF294N42
import ColdInvoiceC7GF336N42
import ColdInvoiceC7GF378N42
import ColdInvoiceC7GF420N42
import ColdInvoiceC7GF462N42
import ColdInvoiceC7GF504N42
import ColdInvoiceC7GF546N42
import ColdInvoiceC7GF588N30
namespace Thomson.DigitRoute.Compact.Cold.U7G
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
noncomputable def zM42to126 : Triple := subtotal 240 Staging.D6.arms C7GF42N42.r C7GF84N42.r
theorem mM42to126 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 84 zM42to126 := Invoice.join (C7GF42N42.ok kLite) (C7GF84N42.ok kLite)
noncomputable def zM0to126 : Triple := subtotal 240 Staging.D6.arms C7GF0N42.r zM42to126
theorem mM0to126 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 126 zM0to126 := Invoice.join (C7GF0N42.ok kLite) (mM42to126 kLite)
noncomputable def zM126to210 : Triple := subtotal 240 Staging.D6.arms C7GF126N42.r C7GF168N42.r
theorem mM126to210 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 84 zM126to210 := Invoice.join (C7GF126N42.ok kLite) (C7GF168N42.ok kLite)
noncomputable def zM210to294 : Triple := subtotal 240 Staging.D6.arms C7GF210N42.r C7GF252N42.r
theorem mM210to294 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 84 zM210to294 := Invoice.join (C7GF210N42.ok kLite) (C7GF252N42.ok kLite)
noncomputable def zM126to294 : Triple := subtotal 240 Staging.D6.arms zM126to210 zM210to294
theorem mM126to294 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 168 zM126to294 := Invoice.join (mM126to210 kLite) (mM210to294 kLite)
noncomputable def zM0to294 : Triple := subtotal 240 Staging.D6.arms zM0to126 zM126to294
theorem mM0to294 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 294 zM0to294 := Invoice.join (mM0to126 kLite) (mM126to294 kLite)
noncomputable def zM294to378 : Triple := subtotal 240 Staging.D6.arms C7GF294N42.r C7GF336N42.r
theorem mM294to378 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 84 zM294to378 := Invoice.join (C7GF294N42.ok kLite) (C7GF336N42.ok kLite)
noncomputable def zM378to462 : Triple := subtotal 240 Staging.D6.arms C7GF378N42.r C7GF420N42.r
theorem mM378to462 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 84 zM378to462 := Invoice.join (C7GF378N42.ok kLite) (C7GF420N42.ok kLite)
noncomputable def zM294to462 : Triple := subtotal 240 Staging.D6.arms zM294to378 zM378to462
theorem mM294to462 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 168 zM294to462 := Invoice.join (mM294to378 kLite) (mM378to462 kLite)
noncomputable def zM462to546 : Triple := subtotal 240 Staging.D6.arms C7GF462N42.r C7GF504N42.r
theorem mM462to546 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 84 zM462to546 := Invoice.join (C7GF462N42.ok kLite) (C7GF504N42.ok kLite)
noncomputable def zM546to618 : Triple := subtotal 240 Staging.D6.arms C7GF546N42.r C7GF588N30.r
theorem mM546to618 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 72 zM546to618 := Invoice.join (C7GF546N42.ok kLite) (C7GF588N30.ok kLite)
noncomputable def zM462to618 : Triple := subtotal 240 Staging.D6.arms zM462to546 zM546to618
theorem mM462to618 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 156 zM462to618 := Invoice.join (mM462to546 kLite) (mM546to618 kLite)
noncomputable def zM294to618 : Triple := subtotal 240 Staging.D6.arms zM294to462 zM462to618
theorem mM294to618 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 324 zM294to618 := Invoice.join (mM294to462 kLite) (mM462to618 kLite)
noncomputable def zM0to618 : Triple := subtotal 240 Staging.D6.arms zM0to294 zM294to618
theorem mM0to618 (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 618 zM0to618 := Invoice.join (mM0to294 kLite) (mM294to618 kLite)
noncomputable def out := zM0to618
theorem ok (kLite : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 618 out := (mM0to618 kLite)
#print axioms ok
end
end Thomson.DigitRoute.Compact.Cold.U7G
