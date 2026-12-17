import ShellPhysicalKLCoef
namespace Thomson.PackedShell
def slab (m : Nat) (v : Nat) : Bank := fun j => (v >>> (m*441*j)) &&& (2^(m*441)-1)
def rest (m b : Nat) (v : Nat) : Bank :=
  let b1 := b * gain
  let w1 := power m 441 b U (slab m v)
  let w2 := power m 441 b1 U (transpose m 21 1 21 w1)
  power m 441 (b1*gain) U (transpose m 21 21 1 w2)
def core (m b : Nat) (v : Bank) (i : Nat) := rest m (b*gain) (power m 9261 b U v i)
def trial (a : Bank) (i goal : Nat) :=
  under 166 441 165 21 (2^162+scale^4*goal) (core 166 (2^50) a i)
end Thomson.PackedShell
