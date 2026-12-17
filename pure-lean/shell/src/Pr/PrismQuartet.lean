import PrismDuo
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74
theorem pay_four {i : I} {n : Fin 55} {t : Tray} {z : Nat}
    (ht : layout (all n) = t)
    (he : residue4 (payTable i 0 (all n) t) (payTable i 1 (all n) t)
                   (payTable i 2 (all n) t) (payTable i 3 (all n) t) = z) :
    Same (cost all i [n]) (z:Int) :=
  point (d:=all) (i:=i) (n:=n) (pay_table ht rfl) (pay_table ht rfl)
    (pay_table ht rfl) (pay_table ht rfl) he
end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.pay_four
