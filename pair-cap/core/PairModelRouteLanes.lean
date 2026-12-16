import PairModelRoutePacket

namespace Thomson.DigitRoute
set_option maxHeartbeats 1800000

theorem transfer_xor (w : Nat) (g : Gate) (x y : Nat) :
    transfer w g (x ^^^ y) = transfer w g x ^^^ transfer w g y := by
  unfold transfer
  split <;>
    simp only [Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right,Nat.shiftLeft_xor_distrib,
      Nat.xor_assoc, Nat.xor_comm,
      show ∀ x y z : Nat, x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) from
        fun x y z => by rw [← Nat.xor_assoc,Nat.xor_comm x y,Nat.xor_assoc]]

theorem run_xor (w : Nat) (g : Plan) (x y : Nat) :
    run w g (x ^^^ y) = run w g x ^^^ run w g y := by
  induction g generalizing x y with
  | nil => rfl
  | cons p ps ih => rw [run,transfer_xor,ih,run,run]

private theorem gate_separated {w n : Nat} {g : Gate} (hs : smooth w n g = true)
    (h : g.swap = true) (i : Nat) (hi : g.d ≤ i) (k : g.mask.testBit (w*i) = true) :
    g.mask.testBit (w*(i-g.d)) = false := by
  simp only [smooth,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hs
  have hh := congrArg (fun a : Nat => a.testBit (w*i)) hs.2
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit,k,
    show w*i ≥ w*g.d from Nat.mul_le_mul_left w hi,decide_true,Bool.true_and] at hh
  rw [Nat.mul_sub_left_distrib,hh]

private theorem packet_shiftRight {w : Nat} {g : Gate} {i : Nat} (hi : g.d ≤ i)
    (v : Nat) : packet w i v >>> (w*g.d) = packet w (i-g.d) v := by
  have hh : w*i = w*(i-g.d)+w*g.d := by rw [← Nat.mul_add,Nat.sub_add_cancel hi]
  unfold packet
  rw [hh,Nat.shiftLeft_add,Nat.shiftLeft_shiftRight]

private theorem packet_forward (w i v d : Nat) :
    packet w i v <<< (w*d) = packet w (i+d) v := by
  rw [packet,packet,Nat.mul_add, Nat.shiftLeft_add]

theorem transfer_packet {w n : Nat} {g : Gate} (hs : smooth w n g = true)
    {v : Nat} (hv : v < 2^w) (i : Nat) :
    transfer w g (packet w i v) = packet w (move w g i) v := by
  by_cases hg : g.swap = true
  · simp only [transfer,move,hg,if_true,Nat.and_xor_distrib_right,masked_packet hs hv]
    by_cases hi : g.d ≤ i
    · rw [packet_shiftRight hi,masked_packet hs hv]
      cases hk : g.mask.testBit (w*i) with
      | true =>
        simp [gate_separated hs hg i hi hk, packet_forward]
      | false =>
        cases hl : g.mask.testBit (w*(i-g.d)) with
        | true =>
          simp only [Bool.false_eq_true,hi,decide_true,Bool.true_and,↓reduceIte,Nat.zero_xor,packet_forward,Nat.sub_add_cancel hi]
          rw [Nat.xor_comm,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
        | false => simp
    · have h0 : packet w i v >>> (w*g.d) = 0 := by
        apply Nat.shiftRight_eq_zero
        rw [packet,Nat.shiftLeft_eq]
        refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)) ?_
        rw [← Nat.pow_add,Nat.add_comm,← Nat.mul_succ]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (by omega))
      rw [h0]
      cases g.mask.testBit (w*i) <;> simp [packet_forward,hi]
  · cases hk : g.mask.testBit (w*i) <;>
      simp [transfer,move,hg,masked_packet hs hv,hk,packet_forward]

def sound (w : Nat) (g : Plan) := ∀ p ∈ g, ∃ n, smooth w n p = true

theorem run_packet {w : Nat} {g : Plan} (hs : sound w g) {v : Nat}
    (hv : v < 2^w) (i : Nat) : run w g (packet w i v) = packet w (path w g i) v := by
  induction g generalizing i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n,hn⟩ := hs p List.mem_cons_self
    rw [run,path,transfer_packet hn hv]
    exact ih (fun z hz => hs z (List.mem_cons_of_mem p hz)) _

end Thomson.DigitRoute
