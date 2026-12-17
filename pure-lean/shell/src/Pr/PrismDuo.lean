import PrismPrepared
import PrismLabel
namespace Thomson.Prism.Route.Fold.U
open Thomson.DigitRoute Thomson.EarlyJet.Price74
theorem pay_two {i : I} {s r : Fin 4} {p : Local} {t : Tray} {z : Nat}
    (ht : layout p = t)
    (he : residue2 (payTable i s p t) (payTable i r p t) = z) :
    Same (stage i s p + stage i r p) (z:Int) :=
  combine (pay_table ht rfl) (pay_table ht rfl) he
theorem link_two (i : I) (n : Fin 55) (a b : Nat)
    (l : Same (stage i 0 (all n) + stage i 1 (all n)) (a:Int))
    (r : Same (stage i 2 (all n) + stage i 3 (all n)) (b:Int)) :
    Same (cost all i [n]) (residue2 a b:Int) := by
  have h : cost all i [n] = packet i (all n) := by simp [cost]
  rw [h,packet,Int.add_assoc (stage i 0 (all n) + stage i 1 (all n))]
  exact combine l r rfl
end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.pay_two
#print axioms Thomson.Prism.Route.Fold.U.link_two
