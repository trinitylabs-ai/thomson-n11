import AnchorJoin725

/- A polynomial interpolating the angular speed can be chosen independently
   on every segment. Each monomial has its integral removed, so neither
   endpoint price changes. Only the sign over the segment has to be proved. -/
namespace Thomson.Graph18.Joined.Envelope725
open Anchor725 Real Set Thomson.Graph18.FaceMVT
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option Elab.async true

def bend (a b : ℝ) (c : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => path a b
  | k+1 => fun t => bend a b c k t + c k * (t^(k+2) - t)
def rateB (a b : ℝ) (c : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => b-a
  | k+1 => fun t => rateB a b c k t + c k * (((k+2:ℕ):ℝ)*t^(k+1) - 1)

theorem ends (a b : ℝ) (c : ℕ → ℝ) (k : ℕ) :
    bend a b c k 0 = a ∧ bend a b c k 1 = b := by
  induction k with
  | zero => simp [bend,path]
  | succ k ih => simp [bend,ih.1,ih.2]

theorem dpath (a b t : ℝ) : HasDerivAt (path a b) (b-a) t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a

theorem bends (a b : ℝ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (bend a b c k) (rateB a b c k t) t := by
  induction k with
  | zero => exact dpath _ _ _
  | succ k ih =>
    have h : HasDerivAt (fun t : ℝ => t^(k+2)) (((k+2:ℕ):ℝ)*t^(k+1)) t := by
      simpa only [mul_one, show k+2-1 = k+1 from rfl] using (hasDerivAt_id' t).fun_pow (k+2)
    exact ih.add ((h.sub (hasDerivAt_id' t)).const_mul (c k))

def dN (b : Bool) (x y u v w : ℝ) :=
  if b then w-u-v else w-(u*y+x*v)
def dV (b : Bool) (x y u v : ℝ) :=
  if b then 4*((-u)*(1-y)+(1-x)*(-v))
  else -(2*x*u)*(1-y^2)+(1-x^2)*(-(2*y*v))

theorem alongNum (b : Bool) {X Y Z : ℝ → ℝ} {u v w t : ℝ}
    (hx : HasDerivAt X u t) (hy : HasDerivAt Y v t) (hz : HasDerivAt Z w t) :
    HasDerivAt (fun r => top b (X r) (Y r) (Z r)) (dN b (X t) (Y t) u v w) t := by
  cases b with
  | false => exact hz.sub (hx.mul hy)
  | true => exact ((hz.const_add 1).sub hx).sub hy

theorem alongDen (b : Bool) {X Y : ℝ → ℝ} {u v t : ℝ}
    (hx : HasDerivAt X u t) (hy : HasDerivAt Y v t) :
    HasDerivAt (fun r => bottom b (X r) (Y r)) (dV b (X t) (Y t) u v) t := by
  cases b with
  | false =>
    have dx : HasDerivAt (fun r => X r ^ 2) (2*X t*u) t := by
      simpa using hx.fun_pow 2
    have dy : HasDerivAt (fun r => Y r ^ 2) (2*Y t*v) t := by
      simpa using hy.fun_pow 2
    exact (dx.const_sub 1).mul (dy.const_sub 1)
  | true => exact ((hx.const_sub 1).mul (hy.const_sub 1)).const_mul 4

def slope (a : A) (x y z t : ℝ) :=
  let u := x - coord a.x
  let v := y - coord a.y
  let X := path (coord a.x) x t
  let Y := path (coord a.y) y t
  let b := a.mode == 2
  speed (alongN a x y z t) (alongV a x y t)
    (dN b X Y u v (z-coord a.z)) (dV b X Y u v)

theorem change_path {a : A} (ha : Anchor725.check a = true)
    {x y z : ℝ} (hx : frame x) (hy : frame y) (hz : frame z)
    (hx0 : frame (coord a.x)) (hy0 : frame (coord a.y)) (hz0 : frame (coord a.z))
    (k : ℕ) (c : ℕ → ℝ)
    (test : ∀ t ∈ Ioo (0:ℝ) 1, -amount a ≤ signOf a *
      (slope a x y z t - rateB (model a (coord a.x) (coord a.y) (coord a.z))
        (model a x y z) c k t)) :
    0 ≤ Delta a x y z := by
  let lo := model a (coord a.x) (coord a.y) (coord a.z)
  let hi := model a x y z
  exact lift (P := bend lo hi c k) (pp := rateB lo hi c k) (nn := fun t => dN (a.mode == 2)
      (path (coord a.x) x t) (path (coord a.y) y t)
      (x-coord a.x) (y-coord a.y) (z-coord a.z))
    (vv := fun t => dV (a.mode == 2) (path (coord a.x) x t) (path (coord a.y) y t)
      (x-coord a.x) (y-coord a.y))
    ha hx hy hz hx0 hy0 hz0 (ends lo hi c k).1 (by rw [(ends lo hi c k).2])
    (fun t _ => alongNum _ (dpath _ _ t) (dpath _ _ t) (dpath _ _ t))
    (fun t _ => alongDen _ (dpath _ _ t) (dpath _ _ t))
    (fun t _ => bends lo hi c k t) test

end
end Thomson.Graph18.Joined.Envelope725
#print axioms Thomson.Graph18.Joined.Envelope725.bends
#print axioms Thomson.Graph18.Joined.Envelope725.ends
#print axioms Thomson.Graph18.Joined.Envelope725.change_path

