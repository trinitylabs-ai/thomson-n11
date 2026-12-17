import PrismTicket
import SideHalfInt42

namespace Thomson.Prism.Route.Cash60
open Thomson.Frame33.Parity.SideHalf

def linearDen : Int := 40 * 60 * 2^22
def intercept : Int := 729 * 2^22
def slope (j : Fin 19) : Int := (-1280) * v22.getD j.val 0
def planeNum (i : I) (s : Fin 4) : Int :=
  intercept + ((List.finRange 19).map fun j =>
    (slope j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def mainScale : Int := 81 * factor
def innerScale : Int := 64 * mainScale / 225
def copyScale : Int := 2 * mainScale / linearDen
def quartic : Int := 81 * 139 * 1024 * C / 829440000
def linearFee : Int := 81 * 139 * C / 230400 + 81 * 139 * C / 360000 + 81 * C / 2^15
def charge60 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share60 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def total60 (i : I) (p : Nat) (v w a b c d : Int) : Int :=
  81*(p:Int) + 4*charge60 (normNum i) v w +
      (-copyScale)*share60 i a b c d
def receipt60 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 281 23557 t
def quotient60 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check60 (i : I) (p : Nat) (v w a b c d : Int) : Bool :=
  let u := total60 i p v w a b c d
  receipt60 u (quotient60 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    copyScale*linearDen = 2*mainScale ∧ innerScale*225 = 64*mainScale := by decide +kernel
theorem room :
    2*(81*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^39 * (209*2^134))) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash60
#print axioms Thomson.Prism.Route.Cash60.positive
#print axioms Thomson.Prism.Route.Cash60.room
