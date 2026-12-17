import PrismTicket
import EarlyJetPrice74Data
import SideHalfInt42
import SideExtraInt

namespace Thomson.Prism.Route.Cash69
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
def innerScale : Int := 1024 * mainScale / 4761
def copyScale : Int := 2 * mainScale / linearDen
def quartic : Int := 81 * 139 * 1024 * C / 2137212900
def linearFee : Int := (81 * 139 * C + 448899) / 448900 + (81 * 139 * C + 476099) / 476100 + 81 * C / 2^15
def charge69 (q v w : Int) : Int :=
  ((-linearFee)*q + quartic*(q*q)) +
    ((-mainScale)*(v+w) + innerScale*(q*w))
def share69 (i : I) (a b c d : Int) : Int :=
  planeNum i 0*a + planeNum i 1*b + planeNum i 2*c + planeNum i 3*d
def shareB69 (i : I) (a b c d : Int) : Int :=
  planeNumB i 0*a + planeNumB i 1*b + planeNumB i 2*c + planeNumB i 3*d
def axis37 : List Int := [2790573222720,(-7741450924681),20636096549790,(-14860948753703),(-6820132167915),24899902987285,4034835987729,(-2331719469344),(-5765270410846),23158612966404,(-14017024278861),4543842222773,2383013929275,17906954987493,24642954227575,(-2638398807211),1218527817929,(-4009352524628),(-8605888656660)]
def lam (j : Fin 19) : Int := axis37.getD j.val 0
def gauge : Int := 25*B
def payScale : Int := 81*C / (gauge^2 * 2^24 * 2^184)
def rowAt (v : Fin 19 → Int) (i : I) (s : Fin 4) : Int :=
  ((List.finRange 19).map fun j =>
    (v j * Fold.signed s (j.val+1)) <<< (384 * frozen.w i (j.val+1))).sum
def quadAt (a b c d : Int) : Int :=
  1550118*gauge^2 + ((-11629023)*8*gauge*a + 1209381*8*gauge*b +
    (-4498416)*8*gauge*c + 1209381*8*gauge*d) +
    7458341*64*(a^2+b^2) + 8633467*64*(c^2+d^2)
def billAt (i : I) (s : Fin 4) : Int :=
  let y := fun k => rowAt ((all 37).coeff k) i s
  quadAt (y 0) (y 1) (y 2) (y 3) * (rowAt lam i s)^4
def shots (i : I) := billAt i 0 + billAt i 1 + billAt i 2 + billAt i 3
theorem exactScale : 0 < payScale ∧ payScale * (gauge^2 * 2^24 * 2^184) = 81*C := by decide +kernel
theorem rows : (∀ j, tally (all 37) j ≤ 2^45) ∧
    ((List.finRange 19).map (fun j => (lam j).natAbs)).sum ≤ 2^49 := by decide +kernel
def total69 (i : I) (p : Nat) (v w a b c d e f g h : Int) : Int :=
  81*(p:Int) + 4*charge69 (normNum i) v w +
      (-copyScale)*share69 i a b c d +
      (-copyScale)*shareB69 i e f g h + (-payScale)*shots i
def receipt69 (u t : Int) : Bool :=
  u % Fold.modulus == (4*t)%Fold.modulus &&
    Cycle.checked 384 279 23557 t
def quotient69 (u : Int) := ((u+(u%4)*Fold.modulus)/4) % Fold.modulus
def check69 (i : I) (p : Nat) (v w a b c d e f g h : Int) : Bool :=
  let u := total69 i p v w a b c d e f g h
  receipt69 u (quotient69 u)
theorem positive : 0 < copyScale ∧ 0 < mainScale ∧
    0 ≤ innerScale ∧ innerScale*4761 ≤ 1024*mainScale := by decide +kernel
theorem room :
    2*(81*2^374 + ((-linearFee).natAbs * 19 + quartic.natAbs * (19*19)) +
       ((-mainScale).natAbs * (1600*2^134 + 220*2^134) +
        innerScale.natAbs * (19*(220*2^134))) +
        (-copyScale).natAbs * (2^40 * (209*2^134)) +
        (-copyScale).natAbs * (2^40 * (209*2^134)) +
        (-payScale).natAbs * (2^126 * (2^49)^4)) < 2^384 := by decide +kernel
end Thomson.Prism.Route.Cash69
#print axioms Thomson.Prism.Route.Cash69.positive
#print axioms Thomson.Prism.Route.Cash69.room

#print axioms Thomson.Prism.Route.Cash69.exactScale
#print axioms Thomson.Prism.Route.Cash69.rows
