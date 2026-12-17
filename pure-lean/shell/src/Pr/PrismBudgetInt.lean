import EarlyJetPrice74Int
namespace Thomson.Prism.Route
open Thomson.EarlyJet.Price74
def C : Int := B^7 * 25^4 * 121
def L : Int := 2^56
def relative (d : Nat) : Int := B^(6-d) * 8^(d-2) * 25^(6-d) * 121
def d2 : Int := 139*5^2*2^282*(2500*64+625*121) + C / 2^15
def d4 : Int := 139*5^2*2^282*2500*64
def factor : Int := C / (L^2)
def tally (p : Local) (j : Fin 4) : Nat :=
  ((List.finRange 19).map fun i => (p.coeff j i).natAbs).sum
def priceSize (p : Local) (t : Term) : Nat :=
  if 2 ≤ t.deg ∧ t.deg ≤ 6 then
    (t.q * relative t.deg).natAbs *
      (tally p 0 ^ t.a * tally p 1 ^ t.b * tally p 2 ^ t.c * tally p 3 ^ t.d)
  else 0
def bill (p : Local) := (p.terms.map (priceSize p)).sum
def bigBill (data : Fin 55 → Local) := ((List.finRange 55).map fun i => bill (data i)).sum
def sizeTest (a k : Nat) : Bool :=
  decide (2*(a + ((-d2).natAbs * 19 + d4.natAbs * (19*19)) + (-factor).natAbs * k) < 2^384)
end Thomson.Prism.Route
