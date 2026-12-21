import Init
/- The common Schur coefficient is stored once for all 17 channels of
   a receipt. Each tail is packed least-significant coordinate first. -/
namespace ExactSoc
set_option Elab.async false
structure Tail where
  q : Nat
  n : Nat
  bits : Nat
  sign : Nat
  block : Nat
structure Record where
  idx : Nat
  d : Nat
  p : Nat
  ch : List Tail

def mag (t : Tail) (i : Nat) : Nat := (t.block >>> (i*t.bits)) % (1 <<< t.bits)
def val (t : Tail) (i : Nat) : Int :=
  if (t.sign >>> i) % 2 = 1 then -Int.ofNat (mag t i) else Int.ofNat (mag t i)
def norm2 (t : Tail) : Nat := ((List.range t.n).map fun i => mag t i * mag t i).sum
def check (p : Nat) (t : Tail) := decide (norm2 t ≤ p*t.q)
def shape : List Nat := [27,27,51,45,66,57,75,63,78,63,75,57,66,45,51,27,30]
def accept (r : Record) : Bool :=
  decide (0 < r.d) && decide (r.ch.map Tail.n = shape) && r.ch.all (check r.p)
theorem accepts (r : Record) (h : accept r = true) :
    0 < r.d ∧ r.ch.map Tail.n = shape ∧ ∀ t ∈ r.ch, norm2 t ≤ r.p*t.q := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,check] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
end ExactSoc
#print axioms ExactSoc.accepts
