import Init

/- The controls are homogeneous coefficients rather than Bernstein
   coefficients.  All binomial factors are positive.  No divisions, powers
   of floating-point numbers or tolerance decisions occur in this checker. -/
namespace Laurent725
set_option Elab.async false
def Q : Int := 4722366482869645213696
def plus : List Int → List Int → List Int
  | x::xs, y::ys => (x+y) :: plus xs ys
  | _, _ => []
def prod (l h : Int) (u : List Int) : List Int :=
  plus ((u.map (fun a => l*a)) ++ [0]) (0 :: u.map (fun a => h*a))
def power : Nat → List Int
  | 0 => [1]
  | n+1 => prod 1 1 (power n)
def transform (l h : Int) : List Int → List Int
  | [] => []
  | c::cs => plus ((power cs.length).map (fun a => c*a)) (prod l h (transform l h cs))
def allPos (l h : Int) (v : List Int) := (transform l h v).all (fun a => decide (0 ≤ a))
def scale : List Int → List Int
  | [] => []
  | c::cs => (c * Q ^ cs.length) :: scale cs
def adjust (t : Int) : List Int → List Int
  | a::b::v => a :: (b-t) :: v
  | _ => []
structure Pair where
  l : Int
  h : Int
  den : Int
  given : Int
  a : List Int
def pass (p : Pair) := decide (0 < p.den ∧ 0 < p.l ∧ p.l < p.h ∧ p.a.length = 10) &&
  allPos p.l p.h (scale (adjust (p.given * p.den) p.a))
def sample : Pair := ⟨2, 3, 1, 1, [1,1,0,0,0,0,0,0,0,0]⟩
theorem pilot : pass sample = true := by decide +kernel
end Laurent725
#print axioms Laurent725.pilot
