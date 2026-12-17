import EarlyJetKroCore
namespace Thomson.EarlyJet.Kro.Atom
def q4 (s : Atom) (w : Nat) :=
  ((((s.d4 w).scale s.a).sum (((((d1 w).mul (s.d3 w)).scale (8*s.e)).sum (((s.d2 w).mul (s.d2 w)).scale 6)).scale s.b)).sum (((((d1 w).mul (d1 w)).mul (s.d2 w)).scale (36*s.e)).scale s.c))
def q5 (s : Atom) (w : Nat) :=
  ((((s.d5 w).scale s.a).sum (((((d1 w).mul (s.d4 w)).scale 10).sum (((s.d2 w).mul (s.d3 w)).scale 20)).scale s.b)).sum ((((((d1 w).mul (d1 w)).mul (s.d3 w)).scale (60*s.e)).sum ((((d1 w).mul (s.d2 w)).mul (s.d2 w)).scale 90)).scale s.c))
def q6 (s : Atom) (w : Nat) :=
  ((((s.d6 w).scale s.a).sum ((((((d1 w).mul (s.d5 w)).scale (12*s.e)).sum (((s.d2 w).mul (s.d4 w)).scale 30)).sum (((s.d3 w).mul (s.d3 w)).scale (20*s.e))).scale s.b)).sum (((((((d1 w).mul (d1 w)).mul (s.d4 w)).scale (90*s.e)).sum ((((d1 w).mul (s.d2 w)).mul (s.d3 w)).scale (360*s.e))).sum ((((s.d2 w).mul (s.d2 w)).mul (s.d2 w)).scale 90)).scale s.c))
def q7 (s : Atom) (w : Nat) :=
  ((((s.d7 w).scale s.a).sum ((((((d1 w).mul (s.d6 w)).scale 14).sum (((s.d2 w).mul (s.d5 w)).scale 42)).sum (((s.d3 w).mul (s.d4 w)).scale 70)).scale s.b)).sum ((((((((d1 w).mul (d1 w)).mul (s.d5 w)).scale (126*s.e)).sum ((((d1 w).mul (s.d2 w)).mul (s.d4 w)).scale 630)).sum ((((d1 w).mul (s.d3 w)).mul (s.d3 w)).scale (420*s.e))).sum ((((s.d2 w).mul (s.d2 w)).mul (s.d3 w)).scale 630)).scale s.c))
def q8 (s : Atom) (w : Nat) :=
  ((((s.d8 w).scale s.a).sum (((((((d1 w).mul (s.d7 w)).scale (16*s.e)).sum (((s.d2 w).mul (s.d6 w)).scale 56)).sum (((s.d3 w).mul (s.d5 w)).scale (112*s.e))).sum (((s.d4 w).mul (s.d4 w)).scale 70)).scale s.b)).sum (((((((((d1 w).mul (d1 w)).mul (s.d6 w)).scale (168*s.e)).sum ((((d1 w).mul (s.d2 w)).mul (s.d5 w)).scale (1008*s.e))).sum ((((d1 w).mul (s.d3 w)).mul (s.d4 w)).scale (1680*s.e))).sum ((((s.d2 w).mul (s.d2 w)).mul (s.d4 w)).scale 1260)).sum ((((s.d2 w).mul (s.d3 w)).mul (s.d3 w)).scale (1680*s.e))).scale s.c))
end Thomson.EarlyJet.Kro.Atom
