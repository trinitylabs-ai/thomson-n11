import EarlyJetSpeed
import EarlyJetFifth

namespace Thomson.EarlyJet
open Finset
noncomputable section
namespace Four

structure Derivatives where
  v : ℝ
  b1 : ℝ
  b2 : ℝ
  b3 : ℝ

def derivatives (b : Cubic) (c : ℝ) : Derivatives :=
  ⟨b.ev c, b.b1 + 2*b.b2*c + 3*b.b3*c^2, b.b2 + 3*b.b3*c, b.b3⟩

def q1 (k : Derivatives) (l : ℝ) := k.b1*l
def q2 (k : Derivatives) (l d : ℝ) := k.b1*d + k.b2*l^2
def q3 (k : Derivatives) (l d t : ℝ) := k.b1*t + 2*k.b2*l*d + k.b3*l^3
def q4 (k : Derivatives) (l d t v : ℝ) :=
  k.b1*v + k.b2*(2*l*t+d^2) + 3*k.b3*l^2*d

def upto (k : Derivatives) (l d t v r : ℝ) :=
  k.v + q1 k l*r + q2 k l d*r^2 + q3 k l d t*r^3 + q4 k l d t v*r^4

set_option maxHeartbeats 1300000 in
theorem eval (b : Cubic) (a : Series) (r : ℝ) :
    tval (b.jet a) r 5 =
      upto (derivatives b (a 0)) (a 1) (a 2) (a 3) (a 4) r := by
  norm_num [tval,Cubic.jet,conv,sum_range_succ,upto,derivatives,q1,q2,q3,q4,Cubic.ev]
  ring

/-- Six scalar inputs at a pair of sites. No frame rotation or normalization. -/
structure Raw where
  c : ℝ
  l : ℝ
  w : ℝ
  d : ℝ
  x : ℝ
  y : ℝ

namespace Raw
def dot1 (p : Raw) := p.l+p.w
def dot2 (p : Raw) := p.d-p.c*(p.x+p.y)/2
def dot3 (p : Raw) := -((p.x+3*p.y)*p.l+(3*p.x+p.y)*p.w)/6
def dot4 (p : Raw) := (p.c*(p.x^2+6*p.x*p.y+p.y^2)-4*(p.x+p.y)*p.d)/24
def total (p : Raw) (b : Cubic) (r : ℝ) :=
  upto (derivatives b p.c) p.dot1 p.dot2 p.dot3 p.dot4 r

def flow (p : Raw) : ℕ → Channels
  | 0 => (p.c,p.l,p.w,p.d)
  | n+1 => step p.x p.y (p.flow n)

set_option maxHeartbeats 1000000 in
theorem eval_flow (p : Raw) (b : Cubic) (r : ℝ) :
    tval (b.jet (reads p.flow)) r 5 = p.total b r := by
  rw [eval]
  unfold total
  congr 1
  all_goals norm_num [reads,flow,step,dot1,dot2,dot3,dot4,Nat.factorial]
  all_goals ring

end Raw
end Four
end
end Thomson.EarlyJet
