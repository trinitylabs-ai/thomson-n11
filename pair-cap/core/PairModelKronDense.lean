import PairModelKronSpace

namespace Thomson.Radix.Kron

/-! The input polynomials are arbitrary witnesses. Columns use tightly
packed data for storage, expanding to the same checked simplex format.
No correctness assumption on the unpacker is required. -/
def expandRow (w b : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%(2^b) + (expandRow w b n (x >>> b) <<< w)

def expandFace (w b : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => expandRow w b (n+1) x :: expandFace w b n (x >>> ((n+1)*b))

def expandTube (w b : Nat) : Nat → Nat → Crop
  | 0,_ => []
  | n+1,x => expandFace w b (n+1) x :: expandTube w b n (x >>> ((n+1)*(n+2)/2*b))

def colPack (s : Plan) (x : Nat) := expandTube s.w (s.a+1) s.n x

end Thomson.Radix.Kron
