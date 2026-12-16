import HarmonicBottle
namespace Thomson.Radix.Fan
/-! A frame per (cross degree, orientation). Entire segment checked, including zeros. -/
inductive Traced (v : List Ray) : Nat → List Raw → Prop where
  | nil : Traced v 102 []
  | more {i : Nat} {a : Raw} {t : List Raw} :
    gridEq (i/6) (collect v i) (raw a) = true →
    Traced v (i+1) t → Traced v i (a::t)

def ranged (v : List Ray) := v.all fun r => r.id < 102
end Thomson.Radix.Fan
