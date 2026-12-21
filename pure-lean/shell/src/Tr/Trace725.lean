import Columns725
import LocalPSD

namespace Thomson.Label725
open Finset
set_option Elab.async true
set_option maxHeartbeats 1600000
noncomputable section
variable {n : ℕ} (A : Fin n → Fin n → ℝ) (d : Fin n → ℝ)

/-- The original trace including the diagonal fee for the shifted PSD matrix. -/
def priceTrace (K : Kernel) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, A i j * K i.val j.val) + ∑ i : Fin n, d i * K i.val i.val

theorem trace_col (x : ℕ → ℝ) :
    priceTrace A d (fun i j => x i * x j) =
      LocalPSD.quad A (fun i => x i.val) + ∑ i, d i * x i.val ^ 2 := by
  unfold priceTrace LocalPSD.quad
  congr 1
  · refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    ring
  · exact sum_congr rfl (fun i _ => by ring)

theorem trace_plus (K L : Kernel) :
    priceTrace A d (fun i j => K i j + L i j) = priceTrace A d K + priceTrace A d L := by
  simp only [priceTrace, mul_add, sum_add_distrib]
  ring

theorem trace_mul (K : Kernel) (r : ℝ) :
    priceTrace A d (fun i j => r * K i j) = r * priceTrace A d K := by
  unfold priceTrace
  rw [mul_add]
  simp only [Finset.mul_sum]
  congr 1
  · refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    ring
  · exact sum_congr rfl (fun i _ => by ring)

theorem trace_sound
    (checked : ∀ x : Fin n → ℝ, 0 ≤ LocalPSD.quad A x + ∑ i, d i * x i ^ 2)
    (K : Kernel) (h : Columns K) : 0 ≤ priceTrace A d K := by
  induction h with
  | vec v =>
    rw [trace_col]
    exact checked _
  | plus _ _ ha hb =>
    rw [trace_plus]
    exact add_nonneg ha hb
  | times c _ ih =>
    rw [trace_mul]
    exact mul_nonneg c ih

end
end Thomson.Label725
#print axioms Thomson.Label725.trace_sound
