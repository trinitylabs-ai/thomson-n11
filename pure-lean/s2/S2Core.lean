import PairModelMixedRaw
import PairModelIdealChunk
import PairModelPort
import MarkedChordData
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Collection
def negA (v : Arm) : Arm := (v.1,scale (-1) v.2)
def debit (d c : Nat) (v : List Arm) :=
  (0 < d ∧ v.all (per d) = true ∧ mass (merge d v) * 100000000 ≤ d * c)
instance (d c : Nat) (v : List Arm) : Decidable (debit d c v) := by
  unfold debit; infer_instance
def accept (i : Nat) := i == 0 || Mixed.canD i
def send (i : Nat) : Vec :=
  if i = 0 then [(34,65536)] else Mixed.sendD Mixed.powers i
def shiftKey (i : Nat) :=
  let t := Four.tr24 i
  34 + (17*t.1+t.2.1)*17 + t.2.2
def recode (v : Vec) : Vec := v.map fun a => (shiftKey a.1,a.2)
def cross (x y : Arm) : Prop :=
  0 < x.1 ∧ y.1 = x.1 * 65536 ∧ x.2.all (fun a => accept a.1) = true ∧
  y.2.all (fun a => decide (a.1%25 ≤ 16)) = true ∧
  Ideal.agrees (Ideal.sorted 16 (Mixed.push send x.2)) (recode y.2)
instance (x y : Arm) : Decidable (cross x y) := by unfold cross; infer_instance
def inject1 (k : Nat) := scale ((8^(24-k):Nat):Int) (Port.phi k)
def replace0 (k : Nat) : Vec :=
  if k = 0 then [(0,1),(1,1)] else [(if k = 1 then 0 else k,1)]
def sortedPush (m : Nat → Vec) (v : Vec) := Ideal.sorted 12 (Mixed.push m v)
def poly (cs : List Int) := GridPoly.atFrac (MarkedChord.powerCoeffs cs) 1 (GridPoly.X 1000000)
end Thomson.R731.Sq
