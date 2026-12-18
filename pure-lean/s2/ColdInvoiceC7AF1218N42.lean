import ColdInvoiceC7AF1218N42A
import ColdInvoiceC7AF1218N42B
namespace Thomson.DigitRoute.Compact.Cold.C7AF1218N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
theorem checkedC : Swift.claim 240 Swift.lite.c Staging.D8.arms.c Staging.D8.zero.c.toNat cols = r.c := by decide +kernel
theorem ok (h : Swift.Correct 240 Staging.D8.s Staging.D8.arms Swift.lite) : Invoice 240 Staging.D8.s Staging.D8.arms Staging.D8.zero 42 r :=
  Swift.invoice h cols rfl checkedFit checkedA checkedB checkedC
#print axioms ok
end
end Thomson.DigitRoute.Compact.Cold.C7AF1218N42
