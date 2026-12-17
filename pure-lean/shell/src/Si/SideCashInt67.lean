import PrismTicket
import SideHalfInt42
import SideExtraInt

namespace Thomson.Prism.Route.Cash67
open Thomson.Frame33.Parity.SideHalf

def linearDen : Int := 256 * 67 * 2^22
def intercept : Int := 4445 * 2^22
def slope (j : Fin 19) : Int := (-8192) * v22.getD j.val 0
def planeNum (i : I) (s : Fin 4) : Int :=
  intercept + ((List.finRange 19).map fun j =>
    (slope j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def interceptB : Int := 9438 * 2^22
def slopeB (j : Fin 19) : Int := (-8192) * Thomson.Frame33.Parity.SideExtra.v22.getD j.val 0
def planeNumB (i : I) (s : Fin 4) : Int :=
  interceptB + ((List.finRange 19).map fun j =>
    (slopeB j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def mainScale : Int := 81 * factor
def innerScale : Int := 1024 * mainScale / 4489
def copyScale : Int := 2 * mainScale / linearDen
def quartic : Int := 81 * 139 * 1024 * C / 1838694400
def linearFee : Int := (81 * 139 * C + 409599) / 409600 + (81 * 139 * C + 448899) / 448900 + 81 * C / 2^15
def charge67 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share67 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def shareB67 (i : I) (a b c d : Int) : Int :=
  planeNumB i 0*a + planeNumB i 1*b + planeNumB i 2*c + planeNumB i 3*d
def total67 (i : I) (p : Nat) (v w a b c d e f g h : Int) : Int :=
  81*(p:Int) + 4*charge67 (normNum i) v w +
      (-copyScale)*share67 i a b c d +
      (-copyScale)*shareB67 i e f g h
def receipt67 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 279 23557 t
def quotient67 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check67 (i : I) (p : Nat) (v w a b c d e f g h : Int) : Bool :=
  let u := total67 i p v w a b c d e f g h
  receipt67 u (quotient67 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    0 ≤ innerScale ∧ innerScale*4489 ≤ 1024*mainScale := by decide +kernel
theorem room :
    2*(81*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^40 * (209*2^134)) +
        (-copyScale).natAbs * (2^40 * (209*2^134))) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash67
#print axioms Thomson.Prism.Route.Cash67.positive
#print axioms Thomson.Prism.Route.Cash67.room
