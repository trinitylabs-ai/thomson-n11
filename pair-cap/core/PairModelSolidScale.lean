import PairModelSolid

/-! Integer evaluation at 1, using factorials rather than recursive binomials. -/
namespace Thomson.Solid
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def bin (n k : Nat) := fact n / (fact k * fact (n-k))

def signed (l k : Nat) : Int :=
  let c : Int := (bin (2*(l-k)) (l-k) * bin (l-k) k : Nat)
  if k % 2 == 0 then c else -c

theorem weight : ∀ l : Fin 25,
    ((List.range (l.val/2+1)).map (signed l.val)).sum = (2:Int)^l.val := by decide +kernel

end Thomson.Solid
#print axioms Thomson.Solid.weight
