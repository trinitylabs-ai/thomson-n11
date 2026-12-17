/-! Fast reduction of nonnegative signed square sums by a Mersenne modulus.
The theorem also covers zero-bit empty plans, with the usual mod-0 convention. -/
namespace Thomson.DigitRoute

def wrapNat (k x : Nat) :=
  let z := (1 <<< k)-1
  ((x &&& z)+(x >>> k)) % z

def wrapPrice (k : Nat) (x : Int) : Int :=
  if x < 0 then x % (((1 <<< k : Nat):Int)-1) else wrapNat k x.toNat

theorem wrap_correct (k x : Nat) : wrapNat k x = x % ((1 <<< k)-1) := by
  simp only [wrapNat,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have e : x%2^k+x/2^k+(2^k-1)*(x/2^k) = x := by
    rw [Nat.add_assoc,Nat.add_comm (x/2^k),← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.two_pow_pos k),Nat.mod_add_div]
  have p := Nat.add_mul_mod_self_left (x%2^k+x/2^k) (2^k-1) (x/2^k)
  rw [e] at p
  exact p.symm

theorem wrapPrice_correct (k : Nat) (x : Int) :
    wrapPrice k x = x % (((1 <<< k : Nat):Int)-1) := by
  rw [wrapPrice]
  split
  · rfl
  · have h : 1 ≤ (1 <<< k:Nat) := by rw [Nat.one_shiftLeft]; exact Nat.two_pow_pos _
    rw [wrap_correct,Int.natCast_emod,Int.natCast_sub h]; congr 1 <;> omega

end Thomson.DigitRoute
