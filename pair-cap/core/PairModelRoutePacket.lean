import PairModelRoute

namespace Thomson.DigitRoute
set_option maxHeartbeats 1300000

private def marks (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^w * marks w n + 1

private theorem marks_value {w : Nat} (hw : 0 < w) (n : Nat) :
    2^(w*n) - 1 = (2^w-1) * marks w n := by
  have hn : 1 ≤ 2^w := Nat.two_pow_pos w
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    rw [marks, Nat.mul_succ, Nat.pow_add, Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm, ← ih, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hh := Nat.mul_le_mul_left (2^w) (Nat.two_pow_pos (w*n))
    rw [Nat.mul_one] at hh
    rw [Nat.mul_comm (2^(w*n)) (2^w)]
    omega

private theorem interior {w j : Nat} (hj : j < w) (hp : 0 < j)
    {n i : Nat} (hi : i < n) : (marks w n).testBit (w*i+j) = false := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hh : 1 < 2^w := Nat.one_lt_two_pow (by omega)
    rw [marks,Nat.testBit_two_pow_mul_add _ hh]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, if_pos hj]
      rw [Bool.eq_false_iff]
      exact fun h => Nat.ne_of_gt hp (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
    | succ i =>
      rw [Nat.mul_succ, Nat.add_right_comm, if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

theorem gate_uniform {w n : Nat} {g : Gate} (hs : smooth w n g = true)
    (i j : Nat) (hj : j < w) :
    g.mask.testBit (w*i+j) = g.mask.testBit (w*i) := by
  have hw : 0 < w := by omega
  simp only [smooth, Nat.one_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  rcases hs with ⟨⟨small,h⟩,_⟩
  by_cases hi : i < n
  · have h2 : 1 < 2^w := Nat.one_lt_two_pow (by omega)
    rw [Nat.div_eq_of_eq_mul_right (by omega) (marks_value hw n), Nat.sub_sub,
      Nat.add_comm 1] at h
    have mn : marks w n < 2^(w*n) := by
      have hm := Nat.mul_le_mul_right (marks w n) (show 1 ≤ 2^w-1 by omega)
      rw [Nat.one_mul, ← marks_value hw n] at hm
      exact Nat.lt_of_le_of_lt hm (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    induction j with
    | zero => rfl
    | succ j ih =>
      have sub : w*i+(j+1) < w*n := by
        have hm := Nat.mul_le_mul_left w hi
        rw [Nat.mul_succ] at hm
        omega
      have hh := congrArg (fun a : Nat => a.testBit (w*i+(j+1))) h
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_succ mn, interior hj (Nat.succ_pos j) hi, sub,
        decide_true, Bool.not_false, Bool.and_true, Nat.zero_testBit,
        show w*i+(j+1) ≥ 1 from by omega,
        show w*i+(j+1)-1=w*i+j from by omega] at hh
      have eq : g.mask.testBit (w*i+(j+1)) = g.mask.testBit (w*i+j) := by
        revert hh
        cases g.mask.testBit (w*i+(j+1)) <;> cases g.mask.testBit (w*i+j) <;> decide
      exact eq.trans (ih (by omega))
  · have hh : w*n ≤ w*i := Nat.mul_le_mul_left w (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (show w*n ≤ w*i+j by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) hh))]

theorem masked_packet {w n : Nat} {g : Gate} (hs : smooth w n g = true)
    {v : Nat} (hv : v < 2^w) (i : Nat) :
    packet w i v &&& g.mask = if g.mask.testBit (w*i) then packet w i v else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  split
  · rename_i hit
    cases h : (packet w i v).testBit j with
    | false => rfl
    | true =>
      simp only [packet,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have sub : j-w*i < w := by
        apply Nat.lt_of_not_ge
        intro hh
        have t := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
          (Nat.pow_le_pow_right (by decide) hh))
        exact Bool.false_ne_true (t.symm.trans h.2)
      have same := gate_uniform hs i (j-w*i) sub
      rw [Nat.add_sub_of_le h.1,hit] at same
      simp [same]
  · rename_i hit
    cases h : (packet w i v).testBit j with
    | false => simp
    | true =>
      simp only [packet,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have sub : j-w*i < w := by
        apply Nat.lt_of_not_ge
        intro hh
        have t := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
          (Nat.pow_le_pow_right (by decide) hh))
        exact Bool.false_ne_true (t.symm.trans h.2)
      have same := gate_uniform hs i (j-w*i) sub
      rw [Nat.add_sub_of_le h.1] at same
      simp [same,hit]

end Thomson.DigitRoute
