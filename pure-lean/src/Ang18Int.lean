import Init

/-! Outward cosine enclosures. Use the 43 halvings only in the initial scale.
All subsequent multiplications and divisions are integer arithmetic. -/
namespace Thomson.Graph18
namespace AngInt

def S : Int := 2^212

def seed (k : Nat) : Int := S - (k : Int)^2 * 2^105

def lower (k : Nat) : Nat → Int
  | 0 => seed k
  | n+1 => (2 * (max 0 (lower k n))^2) / S - S

def upper (k : Nat) : Nat → Int
  | 0 => seed k + (k : Int)^4
  | n+1 => -((-(2 * (upper k n)^2)) / S) - S

end AngInt

def cosLo (k : Nat) : Int := AngInt.lower k 43 / 2^140
def cosHi (k : Nat) : Int := -((-AngInt.upper k 43) / 2^140)
end Thomson.Graph18
