import EarlyJetPrices
import EarlyJetR4
import EarlyJetX16
import Mathlib.Tactic.FinCases
namespace Thomson.EarlyJet.Packed
open Packet
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem reg : Register := by
  refine ⟨register_sites,?_,?_⟩
  · have h : data.all checkPair = true := by
      have he : data = data.take 5 ++ (data.drop 5).take 10 ++
          (data.drop 15).take 10 ++ (data.drop 25).take 10 ++
          (data.drop 35).take 10 ++ (data.drop 45).take 10 := by rfl
      rw [he]
      simp only [List.all_append,pair0,pair1,pair2,pair3,pair4,pair5,Bool.and_self]
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp h _ he)
  · intro i
    fin_cases i
    · exact charge0
    · exact charge1
    · exact charge2
    · exact charge3
    · exact charge4
    · exact charge5
    · exact charge6
    · exact charge7
    · exact charge8
    · exact charge9
    · exact charge10

theorem planes : ∀ p : C, ∃ l, Licensed p l := by
  intro p
  fin_cases p
  · exact ⟨m0,q0⟩
  · exact ⟨m1,q1⟩
  · exact ⟨m2,q2⟩
  · exact ⟨m3,q3⟩
  · exact ⟨m4,q4⟩
  · exact ⟨m5,q5⟩
  · exact ⟨m6,q6⟩
  · exact ⟨m7,q7⟩
  · exact ⟨m8,q8⟩
  · exact ⟨m9,q9⟩
  · exact ⟨m10,q10⟩
  · exact ⟨m11,q11⟩
  · exact ⟨m12,q12⟩
  · exact ⟨m13,q13⟩
  · exact ⟨m14,q14⟩
  · exact ⟨m15,q15⟩
  · exact ⟨m16,q16⟩
  · exact ⟨m17,q17⟩
  · exact ⟨m18,q18⟩

theorem weighted : (∑ p, ∑ q, ∑ r, fee p q r) ≤ 361*m := price3 reg planes

end Thomson.EarlyJet.Packed
#print axioms Thomson.EarlyJet.Packed.weighted
#print axioms Thomson.EarlyJet.Packed.reg
