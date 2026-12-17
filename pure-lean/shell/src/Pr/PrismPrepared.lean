import PrismCarry
namespace Thomson.Prism.Route.Fold.U
open Thomson.DigitRoute Thomson.EarlyJet.Price74
abbrev Tray := List (Lane × List (Lane × Int))
def layout (p : Local) : Tray :=
  let ts := p.terms.filter allowed
  ((keys ts).take 30).map fun b => (b, bucket b ts)
def payTable (i : I) (s : Fin 4) (p : Local) (t : Tray) :=
  wrapNat (384*23557) (t.map fun e => fastOne (num (coord i s p)) e.1 e.2).sum
theorem pay_table {i : I} {s : Fin 4} {p : Local} {t : Tray} {z : Nat}
    (ht : layout p = t) (he : payTable i s p t = z) :
    Same (Fold.evaluate i s p 0 30) (z:Int) := by
  apply pack_ok
  rw [← ht] at he
  simpa only [payTable,layout,List.map_map,Function.comp_def,pack,List.drop_zero] using he
end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.pay_table
