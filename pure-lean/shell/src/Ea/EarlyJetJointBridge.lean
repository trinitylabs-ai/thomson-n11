import EarlyJetJointChart
import EarlyJetJointAggregate
import EarlyJetJointColumns

namespace Thomson.EarlyJet.Kro.Joint
open Finset Packet Packed Four
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem price_of_matrix {g : List ℕ} (hc : Bank.Complete Bank.blocks 0 g)
    (h₂ : Bank.ok2 g) (h₃ : ∀ p, Bank.ok3 g p) (h₄ : ∀ p q, Bank.check4 g p q = true) :
    Collar.GlobalPrice (localFee Tables.get) := by
  intro u hu t ht hb
  refine Bank.budget Tables.get get Bank.F Bank.correct hc h₂ h₃ h₄ hu ht hb ?_ ?_ ?_
  · have hh := total_bound (fun e => eq02 (Packet.deriv u e.i e.j) (actual u e.i e.j))
      (fun e => eq02 (short e) (rounded u e)) (d:=1/10^14)
      (fun e he => (physical_gap hu e he).2.1)
    rw [collect2] at hh
    simp only [mul_assoc] at hh
    rw [T2,edges_data]
    exact hh
  · have hh := total_bound (fun e => eq03 (Packet.deriv u e.i e.j) (actual u e.i e.j))
      (fun e => eq03 (short e) (rounded u e)) (d:=1/10^14)
      (fun e he => (physical_gap hu e he).2.2)
    rw [collect3] at hh
    rw [T3,edges_data]
    exact hh
  · exact price get tested hu

end Thomson.EarlyJet.Kro.Joint
#print axioms Thomson.EarlyJet.Kro.Joint.price_of_matrix
