import PrismTicket
import SideHalfInt42

namespace Thomson.Prism.Route.Cash64
open Thomson.Frame33.Parity.SideHalf

def linearDen : Int := 8 * 64 * 2^22
def intercept : Int := 137 * 2^22
def slope (j : Fin 19) : Int := (-256) * v22.getD j.val 0
def planeNum (i : I) (s : Fin 4) : Int :=
  intercept + ((List.finRange 19).map fun j =>
    (slope j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def mainScale : Int := 81 * factor
def innerScale : Int := 1 * mainScale / 4
def copyScale : Int := 2 * mainScale / linearDen
def quartic : Int := 81 * 139 * 1024 * C / 1474560000
def linearFee : Int := 81 * 139 * C / 360000 + (81 * 139 * C + 409599) / 409600 + 81 * C / 2^15
def charge64 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share64 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def total64 (i : I) (p : Nat) (v w a b c d : Int) : Int :=
  81*(p:Int) + 4*charge64 (normNum i) v w +
      (-copyScale)*share64 i a b c d
def receipt64 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 279 23557 t
def quotient64 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check64 (i : I) (p : Nat) (v w a b c d : Int) : Bool :=
  let u := total64 i p v w a b c d
  receipt64 u (quotient64 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    0 ≤ innerScale ∧ innerScale*4 ≤ 1*mainScale := by decide +kernel
theorem room :
    2*(81*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^39 * (209*2^134))) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash64
#print axioms Thomson.Prism.Route.Cash64.positive
#print axioms Thomson.Prism.Route.Cash64.room
