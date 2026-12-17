import SideSharpPack
import PrismTicket
import EarlyJetPrice74Data
import SideHalfInt42
import SideExtraInt

namespace Thomson.Prism.Route.Cash73
open Thomson.Frame33.Parity.SideHalf Thomson.EarlyJet.Price74
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

def linearDen : Int := 256 * 69 * 2^22
def intercept : Int := 4149 * 2^22
def slope (j : Fin 19) : Int := (-8192) * v22.getD j.val 0
def planeNum (i : I) (s : Fin 4) : Int :=
  intercept + ((List.finRange 19).map fun j =>
    (slope j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def interceptB : Int := 8988 * 2^22
def slopeB (j : Fin 19) : Int := (-8192) * Thomson.Frame33.Parity.SideExtra.v22.getD j.val 0
def planeNumB (i : I) (s : Fin 4) : Int :=
  interceptB + ((List.finRange 19).map fun j =>
    (slopeB j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum

def mainScale : Int := 81 * factor
def innerScale : Int := 40960000 * mainScale / 214066161
def copyScale : Int := 400 * mainScale / (256*14631*2^22)
def quartic : Int := 81 * 139 * 409600 * C / (4761*214066161)
def linearFee : Int := (81 * 139 * 400 * C + 214066160) / 214066161 + (81 * 139 * C + 476099) / 476100 + 81 * C / 2^15
def charge73 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share73 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def shareB73 (i : I) (a b c d : Int) : Int :=
  planeNumB i 0*a + planeNumB i 1*b + planeNumB i 2*c + planeNumB i 3*d
def shots (i : I) := shotsOf i collection
def total73 (i : I) (p : Nat) (v w a b c d e f g h : Int) : Int :=
  81*(p:Int) + 4*charge73 (normNum i) v w +
      (-copyScale)*share73 i a b c d +
      (-copyScale)*shareB73 i e f g h + (-payScale)*shots i
def receipt73 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 279 23557 t
def quotient73 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check73 (i : I) (p : Nat) (v w a b c d e f g h : Int) : Bool :=
  let u := total73 i p v w a b c d e f g h
  receipt73 u (quotient73 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    0 ≤ innerScale ∧ innerScale*214066161 ≤ 40960000*mainScale := by decide +kernel
theorem room :
    2*(81*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^40 * (209*2^134)) +
        (-copyScale).natAbs * (2^40 * (209*2^134)) +
        (-payScale).natAbs * (32 * (2^171 * (2^60)^2))) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash73
#print axioms Thomson.Prism.Route.Cash73.positive
#print axioms Thomson.Prism.Route.Cash73.room

#print axioms Thomson.Prism.Route.Cash73.exactScale
