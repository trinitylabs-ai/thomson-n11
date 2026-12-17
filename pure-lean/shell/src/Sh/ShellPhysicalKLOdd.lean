import ShellPhysicalKLTotal

/-! Correct interpretation of signed-orthant selection. Odd powers in
a negative coordinate reverse lower and upper interval endpoints. -/
namespace Thomson.PackedShell
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

theorem tile_bound {m x : ℕ} (hm : 0 < m) (h : x < 2^m) (n : ℕ) :
    tile m n x < 2^(m*n) := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile_succ hm,Nat.mul_succ,pow_add,mul_comm (2^(m*n))]
    have hh := Nat.mul_le_mul_left (2^m) (show tile m n x+1 ≤ 2^(m*n) from ih)
    rw [Nat.mul_succ] at hh
    exact lt_of_lt_of_le (Nat.add_lt_add_left h _) hh

theorem odd_segment {d r m : ℕ} (hr : r < m) (hd : d < 21) :
    ((tile (2*m) 10 (2^m-1)) <<< m).testBit (m*d+r) = decide (d%2=1) := by
  rw [Nat.testBit_shiftLeft]
  cases d with
  | zero => simp [show ¬r ≥ m by omega]
  | succ d =>
    rw [Nat.mul_succ,decide_eq_true (by omega : m*d+m+r ≥ m),Bool.true_and,
      show m*d+m+r-m=m*d+r by omega]
    have hp : 2^m-1 < (2:ℕ)^(2*m) := lt_of_lt_of_le
      (Nat.sub_lt (by positivity) (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have he : d = 2*(d/2)+d%2 := (Nat.div_add_mod d 2).symm
    rcases show d%2 = 0 ∨ d%2 = 1 by omega with h|h
    · rw [show m*d+r = 2*m*(d/2)+r by
            rw [h,add_zero] at he
            exact congrArg (·+r) ((congrArg (m*·) he).trans (by ring)),
          tile_at (by omega : d/2 < 10) (by omega : r < 2*m) hp,
          Nat.testBit_two_pow_sub_one,decide_eq_true hr,decide_eq_true (by omega : (d+1)%2=1)]
    · rw [show m*d+r = 2*m*(d/2)+(m+r) by
            rw [h] at he
            exact (congrArg (fun e => m*e+r) he).trans (by ring),
          tile_at (by omega : d/2 < 10) (by omega : m+r < 2*m) hp,
          Nat.testBit_two_pow_sub_one,decide_eq_false (by omega : ¬m+r < m),
          decide_eq_false (by omega : ¬(d+1)%2=1)]

theorem odd_run {s t k d r : ℕ} (hk : k < t) (hd : d < 21) (hr : r < 166*s) :
    (oddRun s t).testBit (166*s*(21*k+d)+r) = decide (d%2=1) := by
  let m := 166*s
  have hm : 0 < m := by unfold m;omega
  have hp : 2^m-1 < (2:ℕ)^(2*m) := lt_of_lt_of_le
    (Nat.sub_lt (by positivity) (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ht : tile (2*m) 10 (2^m-1) <<< m < 2^(166*21*s) := by
    rw [Nat.shiftLeft_eq,show 166*21*s = 2*m*10 + m by unfold m;ring,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (tile_bound (by omega) hp 10) (by positivity)
  have h1 : m*d+r < 166*21*s := by
    have hu := Nat.mul_le_mul_left (166*s) (show d+1 ≤ 21 from hd)
    rw [Nat.mul_succ] at hu
    unfold m
    omega
  rw [oddRun,show 166*2*s = 2*m by unfold m;ring,
    show 166*s*(21*k+d)+r=166*21*s*k+(m*d+r) by unfold m;ring,tile_at hk h1 ht]
  exact odd_segment hr hd

def flip (flag i j k l : ℕ) :=
  ((flag.testBit 0 && decide (i%2=1)) ^^ (flag.testBit 1 && decide (j%2=1)) ^^
    (flag.testBit 2 && decide (k%2=1)) ^^ (flag.testBit 3 && decide (l%2=1)))

theorem mask_at (f i : ℕ) {j k l r : ℕ} (hj : j < 21) (hk : k < 21) (hl : l < 21)
    (hr : r < 166) :
    (oddMask f i).testBit (166*(441*j+(21*l+k))+r) = flip f i j k l := by
  let ix := 166*(441*j+(21*l+k))+r
  have h1 : (oddRun 441 1).testBit ix = decide (j%2=1) := by
    rw [show ix = 166*441*(21*0+j)+(166*(21*l+k)+r) by unfold ix;ring]
    exact odd_run (by decide) hj (by omega)
  have h2 : (oddRun 1 441).testBit ix = decide (k%2=1) := by
    rw [show ix = 166*1*(21*(21*j+l)+k)+r by unfold ix;ring]
    exact odd_run (by omega) hk (by omega)
  have h3 : (oddRun 21 21).testBit ix = decide (l%2=1) := by
    rw [show ix = 166*21*(21*j+l)+(166*k+r) by unfold ix;ring]
    exact odd_run hj hl (by omega)
  change (oddMask f i).testBit ix = _
  have e0 : (2^(166*9261)-1 : ℕ).testBit ix = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by unfold ix;omega)
  rw [oddMask,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor]
  have ht (c : Bool) (z : ℕ) :
      (if c then z else 0).testBit ix = (c && z.testBit ix) := by cases c <;> simp
  simp only [ht,e0,h1,h2,h3,Nat.testBit_zero,Bool.and_true,flip]

theorem signed_read (p q : Bank) (f i : ℕ) {j k l : ℕ}
    (hj : j < 21) (hk : k < 21) (hl : l < 21) :
    read0 (signed p q f) i j k l =
      if flip f i j k l then read0 q i j k l else read0 p i j k l := by
  cases e : flip f i j k l with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,read0,val]
    rw [signed_slot f i _ (fun _ hr => (mask_at f i hj hk hl hr).trans e)]
  | true =>
    simp only [↓reduceIte,read0,val]
    congr 2
    apply Nat.eq_of_testBit_eq
    intro r
    rw [slot_bits,slot_bits]
    by_cases hr : r < 166
    · simp only [signed,Nat.testBit_xor,Nat.testBit_and,mask_at f i hj hk hl hr,e,
        Bool.and_true]
      cases (p i).testBit (166*(441*j+(21*l+k))+r) <;>
        cases (q i).testBit (166*(441*j+(21*l+k))+r) <;> rfl
    · simp [hr]

end Thomson.PackedShell
#print axioms Thomson.PackedShell.signed_read
