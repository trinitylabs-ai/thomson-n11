import Init

/-! Arithmetic shared by scalar nonnegativity checks. Coefficients ascending.
Using chord length in integer grid units keeps shifts division-free.
Checking a chain of endpoints does not trust any search for that chain. -/
namespace Thomson.GridPoly
abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], b => b
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b)::add p q

def scale (s : Int) (p : Poly) := p.map (s * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0::mul p q)

def shift (a : Int) : Poly → Poly
  | [] => []
  | c :: p =>
    let r := shift a p
    add (add [c] (scale a r)) (0::r)

/-- One-sided Horner: a positive suffix can be dropped, a negative
suffix must be paid at the full interval width. -/
def floorOn (w : Int) : Poly → Int
  | [] => 0
  | c :: p => c + w * min 0 (floorOn w p)

def check (p : Poly) (a b : Int) : Bool := decide (a ≤ b ∧ 0 ≤ floorOn (b-a) (shift a p))

def chain (p : Poly) (hi : Int) : Int → List Int → Bool
  | lo, [] => decide (hi ≤ lo)
  | lo, b::bs => check p lo b && chain p hi b bs

/-- Store d−1 to rule out zero and negative denominators by construction. -/
structure Form where
  num : Poly
  pred : Nat

def den (p : Form) : Nat := p.pred + 1

def C (n : Int) (d : Nat := 1) : Form := ⟨[n],d-1⟩
def X (d : Nat := 1) : Form := ⟨[0,1],d-1⟩

def plus (p q : Form) : Form :=
  ⟨add (scale (den q) p.num) (scale (den p) q.num), den p * den q - 1⟩

def neg (p : Form) : Form := ⟨scale (-1) p.num,p.pred⟩
def minus (p q : Form) : Form := plus p (neg q)

def prod (p q : Form) : Form := ⟨mul p.num q.num,den p * den q - 1⟩
def sq (p : Form) := prod p p
def cube (p : Form) := prod p (sq p)

def applyInt (x : Form) : Poly → Form
  | [] => C 0
  | c::cs => plus (C c) (prod x (applyInt x cs))

def atFrac (cs : Poly) (d : Nat) (x : Form) := prod (C 1 d) (applyInt x cs)

/-- Coefficient comparison after cancelling an arbitrary common scalar.
No claim about signs is transferred without a positive scale. -/
def scaled (p : Form) (n : Int) (q : Poly) : Bool :=
  decide (0 < n) && (p.num == scale n q)
end Thomson.GridPoly
