import Init

/-! Integer layer shared by shell and cap certificates. No release imports.
A row with denominator d and constant b is evaluated on features of modulus
at most 1. Dropping rows unsupported outside their native interval is explicit. -/
namespace Thomson.FixedRows
abbrev Chunk := List Int
abbrev Terms := List Chunk
def debit (c : Chunk) : Int := (c.map fun x => (x.natAbs : Int)).sum
def payment (xs : Terms) : Int := (xs.map debit).sum
def size (xs : Terms) : Nat := (xs.map List.length).sum

structure Row where
  den : Nat
  base : Int
  coeff : Terms

def paid (r : Row) : Int := r.base - payment r.coeff

/-- A common integer denominator for the degree-16 and degree-24 arms. -/
def numerator (a b : Row) : Int := paid a * b.den + paid b * a.den
def denominator (a b : Row) : Nat := a.den * b.den

def U15 : Int := 40596450508190617
def scale : Int := 10^25
def check (a b : Row) (goal : Int) : Prop :=
  (goal + U15*10^10) * (denominator a b : Int) ≤ numerator a b * scale
instance (a b : Row) (goal : Int) : Decidable (check a b goal) := by unfold check; infer_instance

/-- The first term pays the marked block, the second the signed interaction
of the same third site. The last three are disjoint pair contributions. -/
structure Marked where
  chord : Int
  joint : Int
  global : Int
  other : Int
  four : Int

def Marked.total (r : Marked) : Int := r.chord + r.joint + r.global + r.other + r.four
structure Refund where
  ordinary : Int
  unused : Int
  force : Int
def Refund.total (r : Refund) : Int := r.ordinary + r.unused + r.force

theorem payment_append (a b : Terms) : payment (a ++ b) = payment a + payment b := by
  simp [payment, List.sum_append]
end Thomson.FixedRows
