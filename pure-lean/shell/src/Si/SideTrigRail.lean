import SideRange
import SideTrigBounds
namespace Thomson.PackedShell.Rail
open Thomson.DelaunayHandoff.ShellPhysical Frame33 Frame33.KL Domain
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def seed (u : Rg) : Rg × Rg :=
  let y := small u 262144
  (add (add (raw G) (neg (small y 2))) (blur (small y 1000000)),
   add (add (raw G) (neg (small y 6))) (blur (small y 4000)))
def boost (v : Rg × Rg) : Rg × Rg :=
  let c := times v.1 v.1
  (add (add c c) (neg (raw G)),times v.2 v.1)
def steps (u : Rg) : Nat → Rg × Rg
 | 0 => seed u
 | n+1 => boost (steps u n)
def trig (u : Rg) : Rg × Rg := steps u 9

theorem base {u : Rg} {x : ℝ} (h : fits u (x^2)) (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    fits (seed u).1 (Real.cos (x/512)) ∧ fits (seed u).2 (Real.sinc (x/512)) := by
  have hr := tiny_angles (x:=x/512) (by positivity) (by linarith)
  have hy : fits (small u 262144) ((x/512)^2) := by
    convert divide h (by norm_num : 0 < ((262144:Int):ℝ)) using 1
    norm_num;ring
  have h1 : fits (small (small u 262144) 2) ((x/512)^2/2) := by
    simpa only [Int.cast_ofNat] using divide hy (by norm_num : 0 < ((2:Int):ℝ))
  have h3 : fits (small (small u 262144) 6) ((x/512)^2/6) := by
    simpa only [Int.cast_ofNat] using divide hy (by norm_num : 0 < ((6:Int):ℝ))
  have h4 : fits (small (small u 262144) 1000000) ((x/512)^2/1000000) := by
    simpa only [Int.cast_ofNat] using divide hy (by norm_num : 0 < ((1000000:Int):ℝ))
  have h5 : fits (small (small u 262144) 4000) ((x/512)^2/4000) := by
    simpa only [Int.cast_ofNat] using divide hy (by norm_num : 0 < ((4000:Int):ℝ))
  constructor
  · have t := plus (plus one (minus h1)) (pad h4 hr.1)
    rw [show (1:ℝ) + -((x/512)^2/2) + (Real.cos (x/512) - (1 - (x/512)^2/2)) = Real.cos (x/512) by ring] at t
    exact t
  · have t := plus (plus one (minus h3)) (pad h5 hr.2)
    rw [show (1:ℝ) + -((x/512)^2/6) + (Real.sinc (x/512) - (1 - (x/512)^2/6)) = Real.sinc (x/512) by ring] at t
    exact t

theorem step_ok {u : Rg} {x : ℝ} (h : fits u (x^2)) (h0 : 0 ≤ x) (h2 : x ≤ 2) (n : ℕ) :
    fits (steps u n).1 (Real.cos (2^n*(x/512))) ∧ fits (steps u n).2 (Real.sinc (2^n*(x/512))) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul,steps] using base h h0 h2
  | succ n ih =>
    rw [pow_succ',mul_assoc,Real.cos_two_mul,sinc_double]
    have c := square ih.1
    rw [two_mul,sub_eq_add_neg]
    exact ⟨plus (plus c c) (minus one),product ih.2 ih.1⟩

theorem trig_ok {u : Rg} {x : ℝ} (h : fits u (x^2)) (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    fits (trig u).1 (Real.cos x) ∧ fits (trig u).2 (Real.sinc x) := by
  have t := step_ok h h0 h2 9
  rw [show (2:ℝ)^9*(x/512) = x by ring] at t
  exact t

end Thomson.PackedShell.Rail
#print axioms Thomson.PackedShell.Rail.trig_ok
