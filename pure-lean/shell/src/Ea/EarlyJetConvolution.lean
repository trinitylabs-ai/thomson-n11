import EarlyJetFour
/-! Derivatives at nonzero dot. Weights include factorial normalization. -/
namespace Thomson.EarlyJet.Kro
open Finset Four
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def f4 (k : Derivatives) (z : ℕ → ℝ) :=
  k.b1*(1*z 4) +
  k.b2*(8*z 1*z 3 + 6*z 2*z 2) +
  k.b3*(36*z 1*z 1*z 2)

def f5 (k : Derivatives) (z : ℕ → ℝ) :=
  k.b1*(1*z 5) +
  k.b2*(10*z 1*z 4 + 20*z 2*z 3) +
  k.b3*(60*z 1*z 1*z 3 + 90*z 1*z 2*z 2)

def f6 (k : Derivatives) (z : ℕ → ℝ) :=
  k.b1*(1*z 6) +
  k.b2*(12*z 1*z 5 + 30*z 2*z 4 + 20*z 3*z 3) +
  k.b3*(90*z 1*z 1*z 4 + 360*z 1*z 2*z 3 + 90*z 2*z 2*z 2)

def f7 (k : Derivatives) (z : ℕ → ℝ) :=
  k.b1*(1*z 7) +
  k.b2*(14*z 1*z 6 + 42*z 2*z 5 + 70*z 3*z 4) +
  k.b3*(126*z 1*z 1*z 5 + 630*z 1*z 2*z 4 + 420*z 1*z 3*z 3 + 630*z 2*z 2*z 3)

def f8 (k : Derivatives) (z : ℕ → ℝ) :=
  k.b1*(1*z 8) +
  k.b2*(16*z 1*z 7 + 56*z 2*z 6 + 112*z 3*z 5 + 70*z 4*z 4) +
  k.b3*(168*z 1*z 1*z 6 + 1008*z 1*z 2*z 5 + 1680*z 1*z 3*z 4 + 1260*z 2*z 2*z 4 + 1680*z 2*z 3*z 3)

theorem convolution4 (b : Cubic) (q : ℕ → Channels) :
    24 * b.jet (reads q) 4 =
      f4 (derivatives b (q 0).1) (fun n => (q n).1) := by
  norm_num [Cubic.jet,conv,sum_range_succ,reads,Nat.factorial,derivatives,f4]
  ring

theorem convolution5 (b : Cubic) (q : ℕ → Channels) :
    120 * b.jet (reads q) 5 =
      f5 (derivatives b (q 0).1) (fun n => (q n).1) := by
  norm_num [Cubic.jet,conv,sum_range_succ,reads,Nat.factorial,derivatives,f5]
  ring

theorem convolution6 (b : Cubic) (q : ℕ → Channels) :
    720 * b.jet (reads q) 6 =
      f6 (derivatives b (q 0).1) (fun n => (q n).1) := by
  norm_num [Cubic.jet,conv,sum_range_succ,reads,Nat.factorial,derivatives,f6]
  ring

theorem convolution7 (b : Cubic) (q : ℕ → Channels) :
    5040 * b.jet (reads q) 7 =
      f7 (derivatives b (q 0).1) (fun n => (q n).1) := by
  norm_num [Cubic.jet,conv,sum_range_succ,reads,Nat.factorial,derivatives,f7]
  ring

theorem convolution8 (b : Cubic) (q : ℕ → Channels) :
    40320 * b.jet (reads q) 8 =
      f8 (derivatives b (q 0).1) (fun n => (q n).1) := by
  norm_num [Cubic.jet,conv,sum_range_succ,reads,Nat.factorial,derivatives,f8]
  ring

theorem flow4 (b : Cubic) (p : Raw) :
    f4 (derivatives b p.c) (fun n => (p.flow n).1) =
      24*Four.q4 (derivatives b p.c) p.dot1 p.dot2 p.dot3 p.dot4 := by
  generalize derivatives b p.c = k
  simp only [f4,Four.q4,Raw.flow,step,Raw.dot1,Raw.dot2,Raw.dot3,Raw.dot4]
  ring

theorem flow_rec (p : Raw) (n : ℕ) :
    (p.flow (n+4)).1 = -2*(p.x+p.y)*(p.flow (n+2)).1 - (p.x-p.y)^2*(p.flow n).1 := by
  simp only [Raw.flow,step]
  ring

end
end Thomson.EarlyJet.Kro
