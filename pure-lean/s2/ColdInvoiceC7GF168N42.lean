import ColdInvoiceC7GF168N42A
import ColdInvoiceC7GF168N42B
namespace Thomson.DigitRoute.Compact.Cold.C7GF168N42
noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
theorem checkedC : Swift.claim 240 Swift.lite.c Staging.D6.arms.c Staging.D6.zero.c.toNat cols = r.c := by decide +kernel
theorem ok (h : Swift.Correct 240 Staging.D6.s Staging.D6.arms Swift.lite) : Invoice 240 Staging.D6.s Staging.D6.arms Staging.D6.zero 42 r :=
  Swift.invoice h cols rfl checkedFit checkedA checkedB checkedC
#print axioms ok
end
end Thomson.DigitRoute.Compact.Cold.C7GF168N42
