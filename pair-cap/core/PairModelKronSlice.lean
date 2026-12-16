import PairModelKronBlocks

namespace Thomson.Radix.Kron

def strips (w : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => (x % 2^((n+1)*w)) :: strips w n (x >>> ((n+1)*w))

end Thomson.Radix.Kron
