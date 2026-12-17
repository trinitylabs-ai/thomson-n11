import EarlyJetKroCore
import EarlyJetKro
import EarlyJetConvolution
namespace Thomson.EarlyJet.Kro
open Four
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

/-- Exact change of coordinates, expressed without square roots. -/
structure ChannelsAt (s : Atom) (y : Point) (r : Raw) : Prop where
  c : (s.p:ℝ)*r.c = s.n
  a : r.l = y.a
  b : r.w = y.c
  x : (s.e:ℝ)*r.x = (s.p:ℝ)^2*(y.a^2+y.b^2)
  z : (s.e:ℝ)*r.y = (s.p:ℝ)^2*(y.c^2+y.d^2)
  d : (s.e:ℝ)*r.d = (s.p:ℝ)*((s.p:ℝ)*(y.b*y.d) - (s.n:ℝ)*(y.a*y.c))

namespace ChannelsAt
variable {s : Atom} {y : Point} {r : Raw}
theorem XX (w : ℕ) (y : Point) : Has w y 2 (Atom.XX w) (y.a^2+y.b^2) :=
  ((Has.first w y).sq (by decide)).add ((Has.second w y).sq (by decide))
theorem YY (w : ℕ) (y : Point) : Has w y 2 (Atom.YY w) (y.c^2+y.d^2) :=
  ((Has.third w y).sq (by decide)).add ((Has.fourth w y).sq (by decide))
theorem P (w : ℕ) (y : Point) :
    Has w y 2 (normWord w) ((y.a^2+y.b^2)+(y.c^2+y.d^2)) := by
  rw [←add_assoc]
  exact (((XX w y).add ((Has.third w y).sq (by decide))).add ((Has.fourth w y).sq (by decide)))
variable (h : ChannelsAt s y r) (w : ℕ)
include h

theorem hx : Has w y 2 (s.X w) ((s.e:ℝ)*r.x) := by
  rw [h.x, ← Int.cast_pow]
  exact (XX w y).scale _
theorem hy : Has w y 2 (s.Y w) ((s.e:ℝ)*r.y) := by
  rw [h.z, ← Int.cast_pow]
  exact (YY w y).scale _
theorem hd : Has w y 2 (s.D w) ((s.e:ℝ)*r.d) := by
  rw [h.d]
  exact ((((Has.second w y).mul (Has.fourth w y) (by decide)).scale _).sub
    (((Has.first w y).mul (Has.third w y) (by decide)).scale _)).scale _

theorem h1 : Has w y 1 (Atom.d1 w) ((s.e:ℝ)^0 * (r.flow 1).1) := by
  simp only [Raw.flow, step,h.a,h.b,pow_zero,one_mul]
  exact (Has.first w y).add (Has.third w y)

theorem h2 : Has w y 2 (s.d2 w) ((s.e:ℝ)^1 * (r.flow 2).1) := by
  have he : (s.e:ℝ)*(r.flow 2).1 = ((2:ℤ):ℝ)*(s.e*r.d) -
      ((s.n*s.p:ℤ):ℝ)*((y.a^2+y.b^2)+(y.c^2+y.d^2)) := by
    simp only [Raw.flow,step,Int.cast_mul,Int.cast_ofNat]
    rw [←h.c]
    linear_combination -r.c*h.x-r.c*h.z
  rw [pow_one,he]
  exact ((h.hd w).scale 2).sub ((P w y).scale _)

theorem h3 : Has w y 3 (s.d3 w) ((s.e:ℝ)^1 * (r.flow 3).1) := by
  have hh := ((((h.hx w).add ((h.hy w).scale 3)).mul (Has.first w y) (by decide)).add
    ((((h.hx w).scale 3).add (h.hy w)).mul (Has.third w y) (by decide))).scale (-1)
  refine Eq.mp (congrArg (Has w y 3 (s.d3 w)) ?_) hh
  simp only [Raw.flow,step,h.a,h.b,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  ring

theorem h4 : Has w y 4 (s.d4 w) ((s.e:ℝ)^2 * (r.flow 4).1) := by
  have hh := ((((P w y).sq (by decide)).add
    (((XX w y).mul (YY w y) (by decide)).scale 4)).scale (s.n*s.p^3)).sub
      ((((h.hx w).add (h.hy w)).mul (h.hd w) (by decide)).scale 4)
  refine Eq.mp (congrArg (Has w y 4 (s.d4 w)) ?_) hh
  push_cast
  rw [←h.c]
  generalize hx : y.a^2+y.b^2 = x
  generalize hy : y.c^2+y.d^2 = z
  have h1 := h.x
  have h2 := h.z
  rw [hx] at h1
  rw [hy] at h2
  simp only [Raw.flow,step]
  linear_combination
    -r.c*((s.e:ℝ)*r.x + (s.p:ℝ)^2*x+6*(s.e:ℝ)*r.y)*h1 -
    r.c*((s.e:ℝ)*r.y + (s.p:ℝ)^2*z+6*(s.p:ℝ)^2*x)*h2

theorem suc {m n : ℕ} {a b : Word}
    (ha : Has w y (m+2) a ((s.e:ℝ)^(n+1)*(r.flow (m+2)).1))
    (hb : Has w y m b ((s.e:ℝ)^n*(r.flow m).1))
    (hm : m+4 ≤ 8) :
    Has w y (m+4) (s.inc w a b) ((s.e:ℝ)^(n+2)*(r.flow (m+4)).1) := by
  have hh := ((((h.hx w).add (h.hy w)).mul ha (by omega)).scale (-2))
  have ht := (((h.hx w).sub (h.hy w)).sq (by decide)).mul hb (by omega)
  rw [show 2+(m+2) = m+4 by omega] at hh
  rw [show 2+2+m = m+4 by omega] at ht
  refine Eq.mp (congrArg (Has w y (m+4) (s.inc w a b)) ?_) (hh.sub ht)
  rw [flow_rec,pow_add,pow_add]
  push_cast
  ring

theorem h5 : Has w y 5 (s.d5 w) ((s.e:ℝ)^2 * (r.flow 5).1) :=
  h.suc w (n:=0) (h.h3 w) (h.h1 w) (by decide)
theorem h6 : Has w y 6 (s.d6 w) ((s.e:ℝ)^3 * (r.flow 6).1) :=
  h.suc w (n:=1) (h.h4 w) (h.h2 w) (by decide)
theorem h7 : Has w y 7 (s.d7 w) ((s.e:ℝ)^3 * (r.flow 7).1) :=
  h.suc w (n:=1) (h.h5 w) (h.h3 w) (by decide)
theorem h8 : Has w y 8 (s.d8 w) ((s.e:ℝ)^4 * (r.flow 8).1) :=
  h.suc w (n:=2) (h.h6 w) (h.h4 w) (by decide)
end ChannelsAt
end
end Thomson.EarlyJet.Kro
