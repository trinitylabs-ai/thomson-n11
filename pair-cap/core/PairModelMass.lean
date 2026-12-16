import PairModelBridgeD
import PairModelCurveRaw
import PairModelLayout

namespace Thomson.Radix.Collection.B6
open Thomson.PairModel.Layout
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def massKey (i : Nat) :=
  if i = 0 then 0
  else if i ≤ 17 then i-1
  else if i ≤ 221 then atSlot orbit3 (i-18) 0
  else atSlot orbit4 (i-222) 0

def massAllowed (i : Nat) : Bool :=
  if i ≤ 17 then true
  else if i ≤ 221 then atSlot orbit3 (i-18) 1 == 0 && atSlot orbit3 (i-18) 2 == 0
  else i ≤ 3900 && atSlot orbit4 (i-222) 1 == 0 && atSlot orbit4 (i-222) 2 == 0 &&
    atSlot orbit4 (i-222) 3 == 0 && atSlot orbit4 (i-222) 4 == 0 && atSlot orbit4 (i-222) 5 == 0

theorem check_constant :
    constant.2.all (fun a => massAllowed a.1) = true ∧
    certificate (2^192) (constant.2.map fun a => (massKey a.1,a.2)) [] := by decide +kernel

def chordAllowed (i : Nat) : Bool := (1 ≤ i && i ≤ 17) || (3901 ≤ i && i ≤ 3934)

def chordPart (i : Nat) : Vec :=
  if i ≤ 17 then scale ((8^(16-(i-1)) : Nat):Int) (Curve.powers (i-1))
  else [(3934-i,(8:Int)^16)]

def chordVec (v : Vec) := v.flatMap fun a => scale a.2 (chordPart a.1)

theorem check_chord :
    chord.2.all (fun a => chordAllowed a.1) = true ∧
    certificate (2^224) (chordVec chord.2) [] := by decide +kernel
end Thomson.Radix.Collection.B6
#print axioms Thomson.Radix.Collection.B6.check_constant
#print axioms Thomson.Radix.Collection.B6.check_chord
