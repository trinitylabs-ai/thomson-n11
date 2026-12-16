import PairModelWire
import PairModelIdealChunk

/-! Backward recurrence for the T24 pole Fourier kernel.
Basis monomials are encoded by (a + 16*b + 256*c). The last two
shifts are exact integer products with t-uv and (1-u²)(1-v²).
Each stage is linear in the size of the frontier polynomial. -/
namespace Thomson.Radix.Four
open Collection Mixed
def plus (a b : Vec) := join 8192 a b
def shift (k : Nat) (s : Int) (x : Vec) := x.map fun a => (a.1+k,a.2*s)
def q (k : Nat) (x : Vec) :=
  let c : Int := if k = 0 then 1 else 2
  plus (shift 256 c x) (shift 17 (-c) x)
def d (x : Vec) :=
  plus (plus (shift 0 (-1) x) (shift 2 1 x)) (plus (shift 32 1 x) (shift 34 (-1) x))

def light (x : Vec) := x.all (fun a => decide (a.1%16 ≤ 13 ∧ a.1/16%16 ≤ 13))
def raw (i j : Nat) : Vec := [(16*i+j,1)]
def step (k : Nat) (f : Factor) (x y z : Vec) :=
  f.valid ∧ f.den = 1 ∧ f.n ≤ 16 ∧ light x = true ∧ light y = true ∧
  Ideal.agrees (plus (f.cost raw) (plus (q k x) (d y))) z

instance (k : Nat) (f : Factor) (x y z : Vec) : Decidable (step k f x y z) := by
  unfold step; infer_instance

inductive Built : Nat → Vec → Vec → Prop where
  | zero (k : Nat) : Built k [] []
  | up {k : Nat} {x y : Vec} {f : Factor} {z : Vec} :
      Built (k+1) x y → step k f x y z → Built k z x
end Thomson.Radix.Four
