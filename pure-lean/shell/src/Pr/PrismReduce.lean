import PrismUnsignedSound
import PairModelRouteFold
/-! Same unsigned projection price as Fold.U, with the Mersenne reduction
also used for the Pair cap projection. The last sum is larger than two
words, which is harmless because wrap_correct has no upper limit. -/
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74 Thomson.DigitRoute

def fastVal (a : Fin 4 → Nat) : Lane → Nat
  | [] => 1
  | [i] => a i
  | i::j::t => wrapNat (384*23557) (a i * fastVal a (j::t))

theorem fastVal_eq (a : Fin 4 → Nat) (l : Lane) : fastVal a l = val a l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l => rw [fastVal,val,ih,wrap_correct]; rfl

def fastOne (a : Fin 4 → Nat) (b : Lane) (terms : List (Lane × Int)) :=
  fastVal a b * (terms.map fun t => times t.2 (fastVal a t.1)).sum

def pack (i : I) (s : Fin 4) (p : Local) (l n : Nat) :=
  let ts := p.terms.filter allowed
  let bs := (((keys ts).drop l).take n)
  wrapNat (384*23557) (bs.map fun b => fastOne (num (coord i s p)) b (bucket b ts)).sum

theorem pack_ok {i : I} {s : Fin 4} {p : Local} {l n t : Nat}
    (h : pack i s p l n = t) :
    Same (Fold.evaluate i s p l n) (t:Int) := by
  apply pay
  simp only [pack,fastOne,fastVal_eq,wrap_correct] at h
  exact h

end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.pack_ok
