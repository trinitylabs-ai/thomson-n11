import AnchorReal725
import AngleCharge725
import AngleSubset725
import Radical725

/- A path may use an arbitrary polynomial correction with fixed endpoints.
   Thus the check need not use the derivative of the original quartic alone.
   The segment joining the endpoints need not satisfy the cap inequality. -/
namespace Thomson.Graph18.Joined.Envelope725
open Anchor725 Real Set Thomson.Graph18.FaceMVT
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option Elab.async true

def signOf (a : A) : ℝ := if a.mode = 1 then -1 else 1
def model (a : A) (x y z : ℝ) : ℝ :=
  quartic a.poly x y z - signOf a * allowance a

theorem align (a : A) (x y z : ℝ) :
    Delta a x y z = signOf a * (ang (top (a.mode == 2) x y z)
      (bottom (a.mode == 2) x y) - model a x y z) := by
  by_cases hm : a.mode = 1 <;> simp only [Delta,model,signOf,hm,if_true,if_false] <;> ring

def alongN (a : A) (x y z t : ℝ) :=
  top (a.mode == 2) (path (coord a.x) x t) (path (coord a.y) y t) (path (coord a.z) z t)
def alongV (a : A) (x y t : ℝ) :=
  bottom (a.mode == 2) (path (coord a.x) x t) (path (coord a.y) y t)

theorem lift {a : A} (ha : Anchor725.check a = true)
    {x y z : ℝ} (hx : frame x) (hy : frame y) (hz : frame z)
    (hx0 : frame (coord a.x)) (hy0 : frame (coord a.y)) (hz0 : frame (coord a.z))
    {nn vv P pp : ℝ → ℝ}
    (origin : P 0 = model a (coord a.x) (coord a.y) (coord a.z))
    (target : model a x y z * signOf a ≤ P 1 * signOf a)
    (dn : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (alongN a x y z) (nn t) t)
    (dv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (alongV a x y) (vv t) t)
    (dp : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt P (pp t) t)
    (test : ∀ t ∈ Ioo (0:ℝ) 1, -amount a ≤ signOf a *
      (speed (alongN a x y z t) (alongV a x y t) (nn t) (vv t) - pp t)) :
    0 ≤ Delta a x y z := by
  have p0 (u v : ℝ) : path u v 0 = u := by unfold path; ring
  have p1 (u v : ℝ) : path u v 1 = v := by unfold path; ring
  have c : amount a ≤ signOf a * (ang (alongN a x y z 0) (alongV a x y 0) - P 0) := by
    rw [origin]
    simp only [alongN,alongV,p0]
    rw [←align,at_origin]
    exact (centre_paid a ha).2
  have h := along dn dv dp (corridor (a.mode == 2) hx0 hy0 hz0 hx hy hz) c test
  simp only [alongN,alongV,p1] at h
  rw [align]
  linarith only [h,target]

end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.lift
#print axioms Thomson.Graph18.Joined.Envelope725.every_anchor
#print axioms Thomson.Graph18.Joined.Envelope725.packet725
#print axioms Thomson.Graph18.Joined.Envelope725.Subset.transfer
#print axioms Thomson.Graph18.Joined.Envelope725.slope_poly

