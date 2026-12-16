import PairModelWire
/-! Exact Chebyshev contraction of the symmetric triple and determinant
blocks after removing triples containing a distinguished unordered edge.
The 55:1 scaling uses the three cyclic placements of that edge. -/
namespace Thomson.Radix.Rest
open Collection Wire Mixed
open Thomson.PairModel.Layout

def key (i : Nat) : Key := (i/25,i/5%5,i%5)
def tag3 (a b c : Nat) : Nat := 25*a+5*b+c
def sorted3 (a b c : Nat) : Nat :=
  let (x,y,z) := asc a b c
  tag3 x y z
def deg (i : Nat) : Key := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),
  (1,0,0),(1,0,1),(1,1,0),(2,0,0)].getD i (0,0,0)
def pair2 (a b : Nat) := [a+b, if b ≤ a then a-b else b-a]
def cross (x y : Key) : Vec :=
  (pair2 x.1 y.1).flatMap fun a =>
    (pair2 x.2.1 y.2.1).flatMap fun b =>
      (pair2 x.2.2 y.2.2).map fun c => (sorted3 a b c,1)
def prod2 (i j : Nat) : Vec := cross (deg i) (deg j)
def det2 (_ _ : Nat) : Vec := [(0,-4),(2,-12),(31,16)]
def sorted_small (i : Nat) := let (a,b,c) := key i; decide (a ≤ b ∧ b ≤ c ∧ a+b+c ≤ 4)

def allSlot (a b c : Nat) : Nat :=
  if a = 0 then (if b = 1 then c else 24) else 144+c

def chosen (a b c : Nat) : Key := (a,min b c,max b c)
def mkSlot (a b c : Nat) : Nat :=
  let (x,y,z) := chosen a b c
  if x = 0 then (if y = 0 then z-1 else if y = 1 then z+3 else 7)
  else if x = 1 then (if y = 0 then z+7 else z+10)
  else if x = 2 then (if y = 0 then z+12 else 15)
  else 16

def testGlobal (i : Nat) := let (a,b,c) := key i
  if b = 0 then a = 0 ∧ c ≤ 4 else
  let j := allSlot a b c
  0 < j ∧ j ≤ 550 ∧ tripT j = (a,b,c)
def testSite (a b c : Nat) := if b+c = 0 then a ≤ 4 else
  let j := mkSlot a b c
  j < 17 ∧ (atSlot marked24 j 0,atSlot marked24 j 1,atSlot marked24 j 2) = chosen a b c
def use (i : Nat) : Prop :=
  let (a,b,c) := key i
  testGlobal i ∧ testSite a b c ∧ testSite b a c ∧ testSite c a b
instance (i : Nat) : Decidable (use i) := by
  unfold use testGlobal testSite; dsimp only; split <;> infer_instance

def dGlobal (u : Data) (i : Nat) : Vec :=
  let (a,b,c) := key i
  if b = 0 then u.margin c else [(allSlot a b c,(u.width:Int))]
def dSite (u : Data) (a b c : Nat) : Vec :=
  if b+c = 0 then scale ((8:Int)^4) (u.marked a) else [(649+mkSlot a b c,(u.width:Int))]
def dRest (u : Data) (i : Nat) : Vec :=
  let (a,b,c) := key i
  scale 55 (dGlobal u i) ++ scale (-1) (dSite u a b c) ++
    scale (-1) (dSite u b a c) ++ scale (-1) (dSite u c a b)

def packed (u : Data) (f g : Factor) (v w : Vec) (r : Arm) :=
  0 < r.1 ∧
    (v ++ w).all (fun a => decide (use a.1)) = true ∧
    same
      (scale (r.1:Int) (push (dRest u)
        (scale ((g.den^2:Nat):Int) v ++ scale ((f.den^2:Nat):Int) w)))
      (scale ((440*f.den^2*g.den^2*u.width:Nat):Int) r.2)
instance (u : Data) (f g : Factor) (v w : Vec) (r : Arm) :
    Decidable (packed u f g v w r) := by unfold packed; infer_instance
end Thomson.Radix.Rest
