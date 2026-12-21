import PCode
namespace PFrame
open Box725
structure RatEnd where
  n : Int
  d : Nat
structure Side where
  lo : RatEnd
  hi : RatEnd
structure Domain where
  x : Side
  y : Side
  z : Side

def sideOK (s : Side) (b : I) : Bool :=
  decide (0 < s.lo.d ∧ 0 < s.hi.d ∧
    b.l * s.lo.d ≤ 262144 * s.lo.n ∧ 262144 * s.hi.n ≤ b.h * s.hi.d)
def small (b : I) := decide (-232 * 262144 ≤ 1000 * b.l ∧ 1000 * b.h ≤ 232 * 262144)
def check (p : Nat) (s : Domain) (b : B) : Bool :=
  sideOK s.x b.x && sideOK s.y b.y && sideOK s.z b.z && small b.x && small b.y &&
  PCode.check p b
end PFrame
