import Ang18Int

namespace Thomson.Graph18

def aok (n ld ud : Int) (k : Nat) : Bool :=
  decide (k ≤ 3216) &&
    (let c := cosHi k
     if 0 ≤ c then decide (0 ≤ n ∧ c^2 * ud ≤ n^2 * (2^72)^2)
     else decide (0 ≤ n ∨ n^2 * (2^72)^2 ≤ c^2 * ld))

end Thomson.Graph18
