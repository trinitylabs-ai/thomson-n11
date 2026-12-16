import HarmonicStencil
namespace Thomson.Radix.Fan
open Ideal Collection
def grade (rs : List Raw) (n : Nat) :=
   (all4 n).map fun q => clean (gather rs q pats)
def tests (rs : List Raw) (n i : Nat) (rows : List UV) :=
  ((all4 n).drop i |>.take rows.length).map (fun q => clean (gather rs q pats)) == rows
def goods (e : Q4) (v : UV) (w : Nat) : Bool :=
  match v with
  | [] => true
  | (k,h,_)::xs => rowPass (w % (2^168)) (k,e.1,e.2.1,e.2.2.1,e.2.2.2,h) &&
                     goods e xs (w >>> 168)

def payout : UV → Nat → Vec
  | [],_ => []
  | (_,_,n)::xs,w => emit (w % (2^168)) n ++ payout xs (w >>> 168)
def fits : List Q4 → List UV → List Nat → Bool
  | _,[],_ => true
  | e::es,x::xs,w::ws => goods e x w && fits es xs ws
  | _,_,_ => false
def pack : List UV → List Nat → Vec
  | [],_ => []
  | _::_,[] => []
  | x::xs,w::ws => payout x w ++ pack xs ws
def combinedRow (v : List UV) (w : List Nat) := sorted 16 (pack v w)
def paid (v : List UV) (w : List Nat) (r : Vec) :=
  (join 8192 (combinedRow v w) (scale (-1) r)).all (fun q => q.2 == 0)
end Thomson.Radix.Fan
