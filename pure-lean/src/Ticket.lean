import Slope

namespace Thomson.Graph18.Fixed
open FaceMVT Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

structure Price where
  a : ℤ
  b : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  need : ℤ
  rim : Bool

def Price.H (p : Price) : I :=
  if p.rim then fract (5667263^2) (10^14) else fract (6222^2) (10^8)
noncomputable def Price.h (p : Price) : ℝ :=
  if p.rim then (5667263/10000000)^2 else h18

def Price.ok (p : Price) (x y z : ℝ) : Prop :=
  if p.rim then shifted p.h x y z ≤ 0 else 0 ≤ shifted p.h x y z

def Price.claim (p : Price) (x y z : ℝ) : Prop :=
  (p.need:ℝ) ≤ (p.a:ℝ)*θ x y z+(p.b:ℝ)*θ y x z+(p.c:ℝ)*θ z x y+
    (p.u:ℝ)*x+(p.v:ℝ)*y+(p.w:ℝ)*z

def credit (p : Price) (m i j k : ℤ) :=
  let x := QPt i
  let y := QPt j
  let z := QPt k
  add (add (add (mul (nt p.u) x) (mul (nt p.v) y)) (mul (nt p.w) z))
    (mul (nt m) (shift p.H x y z))

def angleCheck (a i j k : ℤ) (s : ℕ) := Linear.checkAngle (-a) i i j j k k s

def debit (a b c u m : ℤ) (h X Y Z : I) (i : ℤ) :=
  (mul (slope a b c u m h X Y Z) (sub X (QPt i))).a

def check (p : Price) (X Y Z : I) (m i j k : ℤ) (s t r : ℕ) : Bool :=
  decide (X.a ≤ i ∧ i ≤ X.b) && decide (Y.a ≤ j ∧ j ≤ Y.b) && decide (Z.a ≤ k ∧ k ≤ Z.b) &&
  decide (if p.rim then 0 ≤ m else m ≤ 0) &&
  decide (ready X Y Z) && decide (ready Y X Z) && decide (ready Z X Y) &&
  angleCheck p.a i j k s && angleCheck p.b j i k t && angleCheck p.c k i j r &&
  decide (p.need*Q ≤ (base p.a s).a + (base p.b t).a + (base p.c r).a + (credit p m i j k).a +
      debit p.a p.b p.c p.u m p.H X Y Z i +
      debit p.b p.a p.c p.v m p.H Y X Z j +
      debit p.c p.a p.b p.w m p.H Z X Y k)

inductive Trace where
  | cut
  | pay (m i j k : ℤ) (s t r : ℕ)
  | x (l r : Trace)
  | y (l r : Trace)
  | z (l r : Trace)

def lo (X : I) : I := ⟨X.a,(X.a+X.b)/2⟩
def hi (X : I) : I := ⟨(X.a+X.b)/2,X.b⟩
def ev (p : Price) (X Y Z : I) : Trace → Bool
  | .cut => if p.rim then decide (0 < (shift p.H X Y Z).a) else decide ((shift p.H X Y Z).b < 0)
  | .pay m i j k s t r => check p X Y Z m i j k s t r
  | .x l r => ev p (lo X) Y Z l && ev p (hi X) Y Z r
  | .y l r => ev p X (lo Y) Z l && ev p X (hi Y) Z r
  | .z l r => ev p X Y (lo Z) l && ev p X Y (hi Z) r

end Thomson.Graph18.Fixed
