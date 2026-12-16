import HarmonicUV
import PairModelSolidScale
namespace Thomson.Radix.Fan
open Thomson.Solid

structure Ray where
  id : Nat
  amount : Int
  A : Frame

def component (c m : Nat) (r : Int) (A : Frame) : Ray := ⟨m*6+c,r,A⟩
def family (o : Bool) (m : Nat) (b : Int) (A : Frame) : List Ray :=
  if o then
    let r := b*(m:Int)*((m-1:Nat):Int)
    [component 1 (m-1) (b*(m:Int)) A,
     component 2 (m-2) r A,component 3 (m-2) r (fun i j => A i (j+1)),
     component 4 (m-2) r (fun i j => A (i+1) j),
     component 5 (m-2) r (fun i j => A (i+1) (j+1))]
  else [component 0 m b A]
def Input.jobs (t : Input) :=
  (List.range (t.l/2+1)).flatMap fun k =>
    family t.odd (t.l-2*k) (signed t.l k) (run t.initial k)
def rays (xs : List Input) := xs.flatMap Input.jobs

def combined : List Ray → Frame
  | [],_,_ => []
  | h::t,i,j => if h.amount = 0 then combined t i j else
    blend (translate 0 0 h.amount (h.A i j)) (combined t i j)
def collect (xs : List Ray) (ix : Nat) :=
  combined (xs.filter fun r => r.id == ix)

def clean (v : UV) := v.filter (fun a => a.2.2 != 0)
def gridEq (n : Nat) (x y : Frame) :=
  (List.range (n+1)).all fun i => (List.range (n+1)).all fun j =>
    clean (x i j) == y i j

abbrev Raw := List (List UV)
def raw (m : Raw) : Frame := fun i j => (m.getD i []).getD j []
def slot (v : List Input) (ix : Nat) (x : Raw) : Bool :=
  gridEq (ix/6) (collect (rays v) ix) (raw x)
end Thomson.Radix.Fan
