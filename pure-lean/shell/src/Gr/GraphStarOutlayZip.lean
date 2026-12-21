import GraphStarOutlaySums
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false


namespace PayRadix
open Spread

/-- Keep a complete tail intact when it advances on the other side.
The comparison is on natural-number slots, not on projected real data. -/
def zipper : ℕ → Vec → Vec → Vec
  | 0,l,r => l ++ r
  | _+1,[],r => r
  | _+1,l,[] => l
  | k+1,a::xs,b::ys =>
    if Nat.blt a.1 b.1 then a :: zipper k xs (b::ys)
    else if Nat.blt b.1 a.1 then b :: zipper k (a::xs) ys
    else (a.1,a.2+b.2) :: zipper k xs ys

theorem zip_eq (k : ℕ) (l r : Vec) : zipper k l r = Collection.join k l r := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      obtain ⟨i,u⟩ := a
      cases r with
      | nil => rfl
      | cons b r =>
        obtain ⟨j,z⟩ := b
        rw [zipper, Collection.join]
        simp only [Nat.blt_eq,ih]

def roll : List Vec → List Vec
  | [] => []
  | [x] => [x]
  | x::y::xs => zipper 16384 x y :: roll xs
theorem roll_eq (xs : List Vec) : roll xs = roundPairs xs := by
  induction xs using roll.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 x y xs ih => rw [roll,roundPairs,zip_eq,ih]
def gatherFast : ℕ → List Vec → Vec
 | 0,v => v.flatten
 | _+1,[] => []
 | _+1,[v] => v
 | k+1,x::y::xs => gatherFast k (roll (x::y::xs))
theorem gatherFast_eq (k : ℕ) (xs : List Vec) : gatherFast k xs = addAll k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y xs => rw [gatherFast,addAll,ih,roll_eq]

def quickShort (d : ℕ) (xs : List Arm) :=
  gatherFast 32 (xs.map fun a => merge d [a])
def quickTest (d : ℕ) (xs ys : List Arm) :=
  decide (0<d) && xs.all (per d) && ys.all (per d) &&
  same (trim (quickShort d xs)) (trim (quickShort d ys))
theorem quickSound (d : ℕ) (xs ys : List Arm) (h : quickTest d xs ys = true) :
    priced xs ys := by
  apply contract_ok d
  simpa only [quickTest,quickShort,gatherFast_eq,Spread.contract,short] using h
end PayRadix
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.PayRadix.quickSound
