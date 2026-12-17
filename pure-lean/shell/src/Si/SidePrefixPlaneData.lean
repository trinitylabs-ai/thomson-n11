import ShellPhysicalKLStencil
import ShellPhysicalKLTable

namespace Thomson.Frame33.Collar
open Thomson.Frame33.KL Thomson.PackedShell.Stencil

/-- Integer cap support. The pole's coefficients in an ordered pair frame are a,b,w.
e and t are directed lower roundings of the pole in the second frame. -/
structure Pole where
  n : Fin 55
  bin : Bin
  a : Int
  b : Int
  w : Int
  e : Int
  t : Int
  k : Int
  f : Int
  g : Int
  u : Int
  v : Int

def good (p : Pole) : Prop :=
  verified (pick p.n) p.bin ∧
  p.e*scale ≤ left p.a p.bin.c + left p.b p.bin.s ∧
  right p.a p.bin.c + right p.b p.bin.s ≤ (p.e+1)*scale ∧
  p.t*scale ≤ left p.a p.bin.s - right p.b p.bin.c ∧
  right p.a p.bin.s - left p.b p.bin.c ≤ (p.t+1)*scale ∧
  0 ≤ p.a ∧ 0 ≤ p.e ∧ 0 ≤ p.u ∧ 0 ≤ p.v ∧
  (p.b^2 + p.w^2)*74^2 ≤ p.u^2*10000 ∧
  ((p.t^2 + (p.t+1)^2 - min (p.t^2) ((p.t+1)^2)) + p.w^2)*74^2 ≤ p.v^2*10000 ∧
  3*p.a + p.u ≤ 6*p.f ∧ 3*(p.e+1) + p.v ≤ 6*p.g ∧
  9479127^2 * 3133702600008 + (p.a^2+p.b^2+p.w^2)*10^12 ≤
    2*9479127*(p.k + p.a + p.e - 2)*10^12 ∧
  (∀ z ∈ [p.b,p.w,p.t,p.f,p.g], z.natAbs ≤ 2^25)
instance (p : Pole) : Decidable (good p) := by
  unfold good
  infer_instance

theorem witness {p : Pole} (hp : good p) : verified (pick p.n) p.bin := hp.1
end Thomson.Frame33.Collar
#print axioms Thomson.Frame33.Collar.witness
