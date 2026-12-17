import PrismSplice

/-! Reusable prefix extension. Only the running residue is reified.
The suffix calculation is performed by the kernel rather than supplied
as another literal. -/
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74 Thomson.DigitRoute
theorem carry {i : I} {s : Fin 4} {p : Local} {l k u w : Nat}
    (h : Same (Fold.evaluate i s p 0 l) (u:Int))
    (he : wrapNat (384*23557) (u + pack i s p l k) = w) :
    Same (Fold.evaluate i s p 0 (l+k)) (w:Int) :=
  join h (pack_ok rfl) he
end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.carry
