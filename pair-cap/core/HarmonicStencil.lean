import HarmonicChain
namespace Thomson.Radix.Fan
open Thomson.Solid
abbrev Q4 := Nat × Nat × Nat × Nat
def order4 (q : Q4) := q.1+q.2.1+q.2.2.1+q.2.2.2
def sum4 (i j : Q4) : Q4 :=
  (i.1+j.1,i.2.1+j.2.1,i.2.2.1+j.2.2.1,i.2.2.2+j.2.2.2)
def below (e i : Q4) := e.1 ≤ i.1 ∧ e.2.1 ≤ i.2.1 ∧ e.2.2.1 ≤ i.2.2.1 ∧ e.2.2.2 ≤ i.2.2.2
instance (e i : Q4) : Decidable (below e i) := by unfold below;infer_instance
def diff4 (i j : Q4) : Q4 :=
  (i.1-j.1,i.2.1-j.2.1,i.2.2.1-j.2.2.1,i.2.2.2-j.2.2.2)
def colA (q : Q4) := q.1 + q.2.1
def colB (q : Q4) := q.1 + q.2.2.1
def factor4 (q : Q4) := bin (order4 q) (colA q) * bin (colA q) q.1 * bin (q.2.2.1+q.2.2.2) q.2.2.1
abbrev Patch := Nat × Nat × Nat × Q4 × Int
def validPatch (d : Patch) := d.1 < 6 && order4 d.2.2.2.1 ≤ 3
def atom4 (rs : List Raw) (c : Nat) (q : Q4) :=
  raw (rs.getD (order4 q * 6 + c) []) (colA q) (colB q)
def patch (rs : List Raw) (t : Q4) (d : Patch) : UV :=
  let (c,k,h,e,v) := d
  if below e t then
    let q := diff4 t e
    if order4 q ≤ 16 then translate k h (v*factor4 q) (atom4 rs c q) else []
  else []
def gather (rs : List Raw) (t : Q4) : List Patch → UV
  | [] => []
  | d::ds => blend (patch rs t d) (gather rs t ds)
def all4 (n : Nat) : List Q4 :=
  (List.range (n+1)).flatMap fun a =>
  (List.range (a+1)).flatMap fun b =>
  (List.range (n-a+1)).map fun c => (b,a-b,c,n-a-c)
def pats : List Patch := [
  (0,0,0,(0,0,0,0),1),
  (1,0,0,(1,0,0,1),1),
  (1,0,0,(0,1,1,0),-1),
  (2,1,0,(0,0,1,0),1),
  (2,1,1,(0,0,0,1),-1),
  (2,0,0,(1,0,0,0),-1),
  (2,0,0,(1,0,0,2),1),
  (2,0,1,(0,1,0,0),1),
  (2,0,0,(0,1,1,1),-1),
  (3,1,1,(0,0,1,0),1),
  (3,1,0,(0,0,0,1),-1),
  (3,0,1,(1,0,0,0),-1),
  (3,0,0,(1,0,1,1),1),
  (3,0,0,(0,1,0,0),1),
  (3,0,0,(0,1,2,0),-1),
  (4,0,0,(0,0,1,0),1),
  (4,0,1,(0,0,0,1),-1),
  (4,1,0,(1,0,0,0),-1),
  (4,0,0,(1,1,0,1),1),
  (4,1,1,(0,1,0,0),1),
  (4,0,0,(0,2,1,0),-1),
  (5,0,1,(0,0,1,0),1),
  (5,0,0,(0,0,0,1),-1),
  (5,1,1,(1,0,0,0),-1),
  (5,0,0,(2,0,0,1),1),
  (5,1,0,(0,1,0,0),1),
  (5,0,0,(1,1,1,0),-1)]
theorem pats_ok : pats.all validPatch = true := by decide +kernel
end Thomson.Radix.Fan
