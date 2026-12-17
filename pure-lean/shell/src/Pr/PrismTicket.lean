import PrismRunAppend
import PrismMint
namespace Thomson.Prism.Route
/-! One canonical chamber per sign collection. The quotient is only a
candidate: receipt checks the original multiplied equality and all
23,557 signed lane bounds. The degree and no-wrap proofs are separate. -/
def close4 (a b c d : Int) : Int := summed (summed a b) (summed c d)
def ticket (i : I) (p : Nat) (a b : Int) : Int :=
  let v : Int := ((p:Int)+(p%4 : Nat)*Fold.modulus)/4
  (v+debit (normNum i) a b)%Fold.modulus

def checkTicket (i : I) (p : Nat) (a b : Int) : Bool :=
  receipt i p a b (ticket i p a b)

def columnFee (i : I) (p : Nat) (a b c d e f g h : Int) : Bool :=
  checkTicket i p (close4 a b c d) (close4 e f g h)
end Thomson.Prism.Route
