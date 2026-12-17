import PrismNorm
import PrismCut
namespace Thomson.Prism.Route
def debit (r v w : Int) :=
  ((-d2)*r+d4*(r*r)) + (-factor)*(v+w+(-1)*(r*w))
def receipt (i : I) (p v w t : Int) : Bool :=
  (p+4*debit (normNum i) v w)%Fold.modulus == (4*t)%Fold.modulus &&
  Cycle.checked 384 278 23557 t
end Thomson.Prism.Route
