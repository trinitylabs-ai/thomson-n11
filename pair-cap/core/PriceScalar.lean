import PriceEmbed
import BankData
import PairModelCurveWeights

namespace Thomson.Radix.Small
open Thomson.GridPoly Thomson.MarkedChord Thomson.FixedRows.B6.Bank
open Collection
def legSlot (k : Nat) := if k = 0 then 0 else 550+k
def Leg (a : Arm) (q : Nat) (v : Vec) : Prop :=
  v.all (fun z => decide (z.1 ≤ 49)) = true ∧
  0 < a.1 ∧ 0 < Curve.scaleL*q ∧
  certificate (2^512) (Radix.scale (Curve.scaleL*q) a.2) (Radix.scale a.1 (Free.embed legSlot v))
instance (a : Arm) (q : Nat) (v : Vec) : Decidable (Leg a q v) := by unfold Leg; infer_instance

/-- One scale for both pricing families. For T, the unit pivot is separate:
the ν1 term is absent, and there is no zero-th local slot. -/
structure Packet where
  L : Nat
  H : Nat
  den : Nat
  da : Poly
  first : Int
  tailT : Poly
  mark : Poly
  k0 : Int
  floor : Int
  scale : Nat

def Packet.ta (a : Packet) := a.first :: 0 :: a.tailT
def Packet.dataD (a : Packet) := (seq mapD 0 a.da).reverse
def Packet.dataT (a : Packet) :=
  (0,a.k0) :: ((551,a.first)::seq mapT 2 a.tailT ++ seq mapM 1 a.mark)
def Packet.links (a : Packet) (s u v : Arm) :=
  0 < a.den ∧ 0 < a.scale ∧ a.L < a.H ∧ a.da.length ≤ 34 ∧
  a.tailT.length ≤ 48 ∧ a.mark.length ≤ 49 ∧
  test (a.den*s.1) [s,(a.den,Radix.scale (-1) a.dataD)] ∧
  test (a.den*u.1*v.1) [u,v,(a.den,Radix.scale (-1) a.dataT)]
instance (a : Packet) (s u v : Arm) : Decidable (a.links s u v) := by unfold Packet.links;infer_instance

def edgeVar := X Q
def zedge := minus edgeVar (C 1)
def phase (l h : Nat) := prod (C 1 (h-l)) (minus (prod (C 2) (X 1)) (C (l+h)))
def Packet.common (a : Packet) :=
  plus (atFrac (powerCoeffs a.da) a.den zedge)
    (atFrac (powerCoeffs a.ta) a.den zedge)
def Packet.ordinary (a : Packet) :=
  minus a.common (prod edgeVar (C a.floor a.scale))
def Packet.markedPrice (a : Packet) :=
  plus (prod edgeVar (C a.k0 a.den))
    (prod (C a.L Q) (atFrac (powerCoeffs (0::a.mark)) a.den (phase a.L a.H)))
def Packet.selected (a : Packet) :=
  plus (plus a.common (prod (C 55) a.markedPrice))
    (prod (C 54) (prod edgeVar (C a.floor a.scale)))

def Packet.ord (a : Packet) (cuts : List Int) :=
  chain a.ordinary.num (2*Q+1) a.L cuts = true
def Packet.sel (a : Packet) (cuts : List Int) :=
  chain a.selected.num (a.H+1) a.L cuts = true
instance (a : Packet) (ks : List Int) : Decidable (a.ord ks) := by unfold Packet.ord;infer_instance
instance (a : Packet) (ks : List Int) : Decidable (a.sel ks) := by unfold Packet.sel;infer_instance
end Thomson.Radix.Small
