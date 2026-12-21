import Lane725
/- The same integer proof works for the added T16 and chord PSD blocks.
   The packed tail makes the certificates slightly larger but computes
   each entry of LLᵀ by one carry-safe natural-number product. -/
namespace GlobalGram
structure Block where
  off : Nat
  n : Nat
  reserve : Nat
  data : List (Nat × Nat)
def K : Int := 18446744073709551616
def R : Int := 13043817825332782212
def B : Nat := 2^175
def offset : Nat := 2^83
def bound : Nat := 2^84
def get (b : Block) (i : Nat) : Nat × Nat := b.data[i]?.getD (0,0)
def read (b : Block) (i j : Nat) : Int :=
  Int.ofNat (((get b (max i j)).1 >>> (100*min i j)) % 2^100) - Int.ofNat (2^99)
def u (b : Block) (i j : Nat) : Nat :=
  if i < j then offset else ((get b i).2 >>> (84*j)) % bound
def x (b : Block) (i j : Nat) : Int := Int.ofNat (u b i j) - Int.ofNat offset
def mass (b : Block) (i : Nat) := Kronecker.dot b.n (u b i) (fun _ => 1)
def lhs (b : Block) (i : Nat) := Kronecker.pack B b.n (u b i)
def rhs (b : Block) (i : Nat) := Kronecker.revPack B b.n (u b i)
def dot (b : Block) (i j : Nat) : Int :=
  Int.ofNat ((lhs b i * rhs b j / B^(b.n-1)) % B) + Int.ofNat (b.n*offset*offset)
    - Int.ofNat ((mass b i + mass b j)*offset)
def ab (z : Int) := Int.ofNat z.natAbs
def fee (b : Block) (i j : Nat) : Int :=
  let a := read b i j
  let v := dot b i j
  if i = j then ab (a*K-v) else max (ab (a*R-v)) (ab (a*(R+1)-v))
def charge (b : Block) (i j : Nat) := if i < j then fee b j i else fee b i j
def check (b : Block) : Bool :=
  let ids := List.range b.n
  decide (b.n ≤ 70) && ids.all fun i => decide ((ids.map (charge b i)).sum ≤ Int.ofNat b.reserve * K)

theorem less (b : Block) (i j : Nat) : u b i j < bound := by
  unfold u
  split
  · decide
  · exact Nat.mod_lt _ (by decide)
theorem raw (b : Block) (hn : b.n ≤ 70) (i j : Nat) :
    (lhs b i * rhs b j / B^(b.n-1)) % B = Kronecker.dot b.n (u b i) (u b j) :=
  Kronecker.packed_dot _ _ _ bound bound B (fun k _ => less b i k)
    (fun k _ => less b j k) (Nat.le_trans (Nat.mul_le_mul_right bound
       (Nat.mul_le_mul_right bound hn)) (by decide))
end GlobalGram
#print axioms GlobalGram.raw
