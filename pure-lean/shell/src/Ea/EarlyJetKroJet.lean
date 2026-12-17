import EarlyJetKroRaw
import EarlyJetKroInt
namespace Thomson.EarlyJet.Kro
open Four
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
structure PricesAt (s : Atom) (k : Derivatives) : Prop where
  a : (s.z:ℝ)*k.b1 = s.a
  b : (s.z:ℝ)*k.b2 = s.b
  c : (s.z:ℝ)*k.b3 = s.c

variable {s : Atom} {k : Derivatives} {y : Point} {r : Raw}
    (h : ChannelsAt s y r) (g : PricesAt s k) (w : ℕ)
include h g
namespace ChannelsAt

theorem c4 : Has w y 4 (s.q4 w) ((s.den 4:ℝ) * f4 k (fun m => (r.flow m).1)) := by
  have hh := ((((h.h4 w).scale s.a).add (((((h.h1 w).mul (h.h3 w) (by decide)).scale (8*s.e)).add (((h.h2 w).mul (h.h2 w) (by decide)).scale 6)).scale s.b)).add (((((h.h1 w).mul (h.h1 w) (by decide)).mul (h.h2 w) (by decide)).scale (36*s.e)).scale s.c))
  refine Eq.mp (congrArg (Has w y 4 (s.q4 w)) ?_) hh
  norm_num only [f4,Atom.den,Nat.reduceDiv,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [←g.a,←g.b,←g.c]
  ring

theorem c5 : Has w y 5 (s.q5 w) ((s.den 5:ℝ) * f5 k (fun m => (r.flow m).1)) := by
  have hh := ((((h.h5 w).scale s.a).add (((((h.h1 w).mul (h.h4 w) (by decide)).scale 10).add (((h.h2 w).mul (h.h3 w) (by decide)).scale 20)).scale s.b)).add ((((((h.h1 w).mul (h.h1 w) (by decide)).mul (h.h3 w) (by decide)).scale (60*s.e)).add ((((h.h1 w).mul (h.h2 w) (by decide)).mul (h.h2 w) (by decide)).scale 90)).scale s.c))
  refine Eq.mp (congrArg (Has w y 5 (s.q5 w)) ?_) hh
  norm_num only [f5,Atom.den,Nat.reduceDiv,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [←g.a,←g.b,←g.c]
  ring

theorem c6 : Has w y 6 (s.q6 w) ((s.den 6:ℝ) * f6 k (fun m => (r.flow m).1)) := by
  have hh := ((((h.h6 w).scale s.a).add ((((((h.h1 w).mul (h.h5 w) (by decide)).scale (12*s.e)).add (((h.h2 w).mul (h.h4 w) (by decide)).scale 30)).add (((h.h3 w).mul (h.h3 w) (by decide)).scale (20*s.e))).scale s.b)).add (((((((h.h1 w).mul (h.h1 w) (by decide)).mul (h.h4 w) (by decide)).scale (90*s.e)).add ((((h.h1 w).mul (h.h2 w) (by decide)).mul (h.h3 w) (by decide)).scale (360*s.e))).add ((((h.h2 w).mul (h.h2 w) (by decide)).mul (h.h2 w) (by decide)).scale 90)).scale s.c))
  refine Eq.mp (congrArg (Has w y 6 (s.q6 w)) ?_) hh
  norm_num only [f6,Atom.den,Nat.reduceDiv,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [←g.a,←g.b,←g.c]
  ring

theorem c7 : Has w y 7 (s.q7 w) ((s.den 7:ℝ) * f7 k (fun m => (r.flow m).1)) := by
  have hh := ((((h.h7 w).scale s.a).add ((((((h.h1 w).mul (h.h6 w) (by decide)).scale 14).add (((h.h2 w).mul (h.h5 w) (by decide)).scale 42)).add (((h.h3 w).mul (h.h4 w) (by decide)).scale 70)).scale s.b)).add ((((((((h.h1 w).mul (h.h1 w) (by decide)).mul (h.h5 w) (by decide)).scale (126*s.e)).add ((((h.h1 w).mul (h.h2 w) (by decide)).mul (h.h4 w) (by decide)).scale 630)).add ((((h.h1 w).mul (h.h3 w) (by decide)).mul (h.h3 w) (by decide)).scale (420*s.e))).add ((((h.h2 w).mul (h.h2 w) (by decide)).mul (h.h3 w) (by decide)).scale 630)).scale s.c))
  refine Eq.mp (congrArg (Has w y 7 (s.q7 w)) ?_) hh
  norm_num only [f7,Atom.den,Nat.reduceDiv,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [←g.a,←g.b,←g.c]
  ring

theorem c8 : Has w y 8 (s.q8 w) ((s.den 8:ℝ) * f8 k (fun m => (r.flow m).1)) := by
  have hh := ((((h.h8 w).scale s.a).add (((((((h.h1 w).mul (h.h7 w) (by decide)).scale (16*s.e)).add (((h.h2 w).mul (h.h6 w) (by decide)).scale 56)).add (((h.h3 w).mul (h.h5 w) (by decide)).scale (112*s.e))).add (((h.h4 w).mul (h.h4 w) (by decide)).scale 70)).scale s.b)).add (((((((((h.h1 w).mul (h.h1 w) (by decide)).mul (h.h6 w) (by decide)).scale (168*s.e)).add ((((h.h1 w).mul (h.h2 w) (by decide)).mul (h.h5 w) (by decide)).scale (1008*s.e))).add ((((h.h1 w).mul (h.h3 w) (by decide)).mul (h.h4 w) (by decide)).scale (1680*s.e))).add ((((h.h2 w).mul (h.h2 w) (by decide)).mul (h.h4 w) (by decide)).scale 1260)).add ((((h.h2 w).mul (h.h3 w) (by decide)).mul (h.h3 w) (by decide)).scale (1680*s.e))).scale s.c))
  refine Eq.mp (congrArg (Has w y 8 (s.q8 w)) ?_) hh
  norm_num only [f8,Atom.den,Nat.reduceDiv,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [←g.a,←g.b,←g.c]
  ring
end ChannelsAt
end
end Thomson.EarlyJet.Kro
