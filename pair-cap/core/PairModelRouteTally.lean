import PairModelRoutePass

/-! Arithmetic-only packet protocol. A Tally hides every intermediate
vector except the final triple of residues. One signed column vector
is sent to all three directions for the same claim. -/
namespace Thomson.DigitRoute
open Thomson.Radix.Sieve

def frame (w : Nat) (p : Plane) := ((1 <<< (w*p.q) : Nat) : Int) - 1

structure AddTriples (w : Nat) (u : Directions) (x y z : Triple) : Prop where
  a : (x.a + y.a) % frame w u.a.p = z.a
  b : (x.b + y.b) % frame w u.b.p = z.b
  c : (x.c + y.c) % frame w u.c.p = z.c

inductive Tally (s : Settings) (u : Directions) (x : Triple) : Nat → Triple → Prop where
  | part {n : Nat} {r : Triple} (data : List Nat) :
      PricePart s u x n r data → Tally s u x n r
  | add {i j : Nat} {a b c : Triple} :
      Tally s u x i a → Tally s u x j b → AddTriples s.w u a b c → Tally s u x (i+j) c

/-- One branch of a three-plane evaluation. The index serves only to
choose the promised residue. Each arm is checked independently. -/
def matchArm (h : Atlas) (r : Triple) (f : Plane) : Int :=
  if f.d == h.a.d then r.a else if f.d == h.b.d then r.b else r.c

structure Distinct (h : Atlas) : Prop where
  ba : h.b.d ≠ h.a.d
  ca : h.c.d ≠ h.a.d
  cb : h.c.d ≠ h.b.d

theorem ay (h : Atlas) (r : Triple) : matchArm h r h.a = r.a := by
  simp [matchArm]

theorem by' {h : Atlas} (hh : Distinct h) (r : Triple) : matchArm h r h.b = r.b := by
  simp [matchArm,hh.ba]

theorem cy {h : Atlas} (hh : Distinct h) (r : Triple) : matchArm h r h.c = r.c := by
  simp [matchArm,hh.ca,hh.cb]

end Thomson.DigitRoute
