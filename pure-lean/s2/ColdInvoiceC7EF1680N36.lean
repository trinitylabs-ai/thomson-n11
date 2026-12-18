import ColdInvoiceC7EF1680N36A
import ColdInvoiceC7EF1680N36B
namespace Thomson.DigitRoute.Compact.Cold.C7EF1680N36
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
theorem checkedC : Swift.claim 240 Swift.lite.c Staging.D7.arms.c Staging.D7.zero.c.toNat cols = r.c := by decide +kernel
theorem ok (h : Swift.Correct 240 Staging.D7.s Staging.D7.arms Swift.lite) : Invoice 240 Staging.D7.s Staging.D7.arms Staging.D7.zero 36 r :=
  Swift.invoice h cols rfl checkedFit checkedA checkedB checkedC
#print axioms ok
end
end Thomson.DigitRoute.Compact.Cold.C7EF1680N36
