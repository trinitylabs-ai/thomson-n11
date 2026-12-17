import Init
/-! Dyadic local scalar prices and transformed linear variables.
The four variables of each term are ordered as physical axes 0,1,2,3. -/
namespace Thomson.EarlyJet.Price74
def B : Int := 2^42

structure Term where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  q : Int
deriving Repr

def Term.deg (t : Term) := t.a + t.b + t.c + t.d

structure Local where
  rows : Fin 4 → List Int
  terms : List Term

def Local.coeff (p : Local) (i : Fin 4) (j : Fin 19) := (p.rows i).getD j.val 0

end Thomson.EarlyJet.Price74
