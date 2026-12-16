import PriceSite
namespace Thomson.Radix.Small
open GridPoly Joint
/-- Integer envelope, with symmetric errors only for the odd powers. -/
structure Frame where
  q0 : Int
  q1 : Int
  e1 : Int
  q2 : Int
  q3 : Int
  e3 : Int
  q4 : Int
  t0 : Int
  t1 : Int
  f1 : Int
  t2 : Int
  c : Int
  A : Int
  B : Int
def Frame.ref (a : Frame) : R :=
  ⟨[a.q0-a.e1-a.e3-a.A,a.q1,a.q2,a.q3,a.q4],1⟩
def Frame.pass (a : Frame) (n : Normal) (l h : Int) (ks js : List Int) :=
  lb n.a0 a.q0 l h ks && lb n.a1 (a.q1-a.e1) l h ks && ub n.a1 (a.q1+a.e1) l h ks &&
  lb n.a2 a.q2 l h ks && lb n.a3 (a.q3-a.e3) l h ks && ub n.a3 (a.q3+a.e3) l h ks &&
  lb n.a4 a.q4 l h ks && lb n.b0 a.t0 l h ks && lb n.b1 (a.t1-a.f1) l h ks &&
  ub n.b1 (a.t1+a.f1) l h ks && lb n.b2 a.t2 l h ks && lb n.c0 a.c l h ks &&
  lb a.ref 0 (-10000000) 10000001 js &&
  decide (0 < a.t2 ∧ 0 < a.c ∧ a.t1^2 ≤ 4*a.t2*(a.t0-a.f1-a.B) ∧ a.B^2 ≤ 4*a.c*a.A)
end Thomson.Radix.Small
