import PrismSplice
import EarlyJetPrice74Data
/-! Compact sums: no external literal is needed between the 220 sign
checks and the single total on a projection. Each sum is a definition. -/
namespace Thomson.Prism.Route.Fold.U
open Thomson.EarlyJet.Price74 Thomson.DigitRoute

def residue4 (a b c d : Nat) := wrapNat (384*23557) (a+b+c+d)
def residue2 (a b : Nat) := wrapNat (384*23557) (a+b)

theorem signedPoint (i : I) (n : Fin 55) (a b c d : Nat)
    (ha : Same (Fold.evaluate i 0 (all n) 0 30) (a:Int))
    (hb : Same (Fold.evaluate i 1 (all n) 0 30) (b:Int))
    (hc : Same (Fold.evaluate i 2 (all n) 0 30) (c:Int))
    (hd : Same (Fold.evaluate i 3 (all n) 0 30) (d:Int)) :
    Same (cost all i [n]) (residue4 a b c d:Int) :=
  point (d:=all) (i:=i) (n:=n) (a:=a) (b:=b) (c:=c) (e:=d) ha hb hc hd rfl

theorem attach (i : I) (l r : List (Fin 55)) (a b : Nat)
    (ha : Same (cost all i l) (a:Int)) (hb : Same (cost all i r) (b:Int)) :
    Same (cost all i (l++r)) (residue2 a b:Int) :=
  span (d:=all) (i:=i) (l:=l) (r:=r) (u:=a) (v:=b) ha hb rfl

theorem receipt55 (i : I) (l : List (Fin 55)) (a b : Nat)
    (ha : Same (cost all i l) (a:Int)) (h : l = List.finRange 55) (hp : a = b) :
    Same (cost all i (List.finRange 55)) (b:Int) := by
  rw [← h,← hp]
  exact ha

end Thomson.Prism.Route.Fold.U
#print axioms Thomson.Prism.Route.Fold.U.signedPoint
#print axioms Thomson.Prism.Route.Fold.U.attach
#print axioms Thomson.Prism.Route.Fold.U.receipt55
