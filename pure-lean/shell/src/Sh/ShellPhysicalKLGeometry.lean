import ShellPhysicalKLNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-! Nonexpansion of the sphere exponential for the relevant velocities.
The argument includes zero velocity at either site and avoids dividing
by small sines. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL Transfer
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

theorem speed_sq (x : Fin 3 → ℝ) : speed x ^ 2 = ∑ k, x k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem inner_factor (x y : Fin 3 → ℝ) :
    ∃ t : ℝ, |t| ≤ 1 ∧ dot x y = t * (speed x * speed y) := by
  have h : |dot x y| ≤ speed x * speed y := by
    refine le_of_sq_le_sq ?_ (show 0 ≤ speed x*speed y from
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs,mul_pow,speed_sq,speed_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rcases (abs_nonneg _).trans h |>.eq_or_lt with hz|hp
  · refine ⟨0,by norm_num,?_⟩
    rw [zero_mul]
    exact abs_nonpos_iff.mp (h.trans_eq hz.symm)
  refine ⟨dot x y / (speed x*speed y),?_,(div_mul_cancel₀ _ hp.ne').symm⟩
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact h

theorem exp_contract {a x y : Fin 3 → ℝ}
    (ha : dot a a = 1) (hx : dot a x = 0) (hy : dot a y = 0)
    (hπ : speed x + speed y ≤ Real.pi) :
    Real.arccos (dot (expRow a x) (expRow a y))^2 ≤ ∑ k, (x k - y k)^2 := by
  obtain ⟨t,ht,he⟩ := inner_factor x y
  have hh := Metric.cos_interp
    (show 0 ≤ speed x from Real.sqrt_nonneg _)
    (show 0 ≤ speed y from Real.sqrt_nonneg _) hπ ht
  have hu : dot (expRow a x) (expRow a y) =
      Real.cos (speed x)*Real.cos (speed y) + t*(Real.sin (speed x)*Real.sin (speed y)) := by
    rw [dot_exp,ha,hx,hy,he,← angle_sinc,← angle_sinc (speed y)]
    ring
  rw [hu]
  refine hh.trans_eq ?_
  simp only [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← speed_sq,← show dot x y = ∑ k, x k * y k by rfl,he]
  ring

theorem speed_bound {v : Fin 19 → ℝ} (hv : lengthSq v ≤ 1) (i : Fin 11) :
    speed (Archive.tangent v i) ≤ 11/10 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [speed_sq]
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun k => ∑ l, Archive.tangent v k l ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  linarith only [hv,h,archive_op v]

def angle (x y : Fin 3 → ℝ) := Real.arccos (dot x y)

theorem angle_chart (u v : Fin 19 → ℝ) (i : Fin 11)
    (hu : speed (Archive.tangent u i) ≤ 11/10)
    (hv : speed (Archive.tangent v i) ≤ 2) :
    angle (Archive.chart 1 u i) (Archive.chart 1 v i) ^ 2 ≤
      ∑ k, (Archive.tangent u i k-Archive.tangent v i k)^2 := by
  simp only [Archive.chart,one_mul,angle]
  exact exp_contract (unit_dot i) (tangent_dot u i) (tangent_dot v i)
    (by linarith only [hu,hv,Real.pi_gt_d2])

theorem speed_completion {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ}
    (hv : lengthSq v ≤ 1) (i : Fin 11) :
    speed (Archive.tangent (complete p (project p v)) i) ≤ 11/10 := by
  apply speed_bound _ i
  rw [lengthSq,norm_complete hp]
  exact (minimal hp _).trans hv

def completed (p : Entry) (y : Fin 4 → ℝ) := Archive.chart 1 (complete p y)

theorem center_movement {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ}
    (hv : lengthSq v ≤ 1) {c : Fin 4 → ℝ} (i : Fin 11)
    (hc : speed (Archive.tangent (complete p c) i) ≤ 2) :
    angle (completed p (project p v) i) (completed p c i) ^ 2 ≤
      ∑ k, (∑ a, lift p i k a*(project p v a-c a))^2 := by
  refine (angle_chart _ _ i (speed_completion hp hv i) hc).trans_eq ?_
  simp only [lift_complete hp,mul_sub,Finset.sum_sub_distrib]

theorem movement {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} (hv : lengthSq v ≤ 1)
    (i : Fin 11) :
    angle (Archive.chart 1 v i) (completed p (project p v) i) ^ 2 ≤
      ∑ k, (Archive.tangent v i k - ∑ a, lift p i k a*project p v a)^2 := by
  refine (angle_chart _ _ i (speed_bound hv i) ((speed_completion hp hv i).trans
    (by norm_num))).trans_eq ?_
  simp only [lift_complete hp]

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.center_movement
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.movement
/-! Propagate widths of a physical four-coordinate box to all sites.
At its two selected sites use the exact two-coordinate radius rather
than a global norm bound. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL Transfer
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

theorem speed_mul_sum {A : Fin 3 → Fin 4 → ℝ} {u w : Fin 4 → ℝ}
    (hu : ∀ a, |u a| ≤ w a) {n : Fin 4 → ℝ}
    (hn : ∀ a, speed (fun k => A k a) ≤ n a) :
    speed (fun k => ∑ a, A k a * u a) ≤ ∑ a, n a*w a := by
  let x := fun k => ∑ a, A k a * u a
  have hx : 0 ≤ speed x := Real.sqrt_nonneg _
  have hl (a) : |dot x (fun k => A k a)| ≤ speed x*n a := by
    obtain ⟨t,ht,he⟩ := inner_factor x (fun k => A k a)
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg hx (show 0 ≤ speed _ from Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (mul_nonneg hx (Real.sqrt_nonneg _)) ht).trans
      (mul_le_mul_of_nonneg_left (hn a) hx)
  have hnn (a) : 0 ≤ n a := (show 0 ≤ speed _ from Real.sqrt_nonneg _).trans (hn a)
  have hw (a) : 0 ≤ w a := (abs_nonneg _).trans (hu a)
  rcases hx.eq_or_lt with hz|hp
  · change speed x ≤ _
    rw [← hz]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hnn a) (hw a)
  have hse : speed x * speed x = ∑ a, dot x (fun k => A k a) * u a := by
    rw [← sq,speed_sq,Finset.sum_congr rfl (show ∀ k ∈ Finset.univ, x k^2 =
        ∑ a, x k*A k a*u a from fun k _ => by
      simp only [mul_assoc,← Finset.mul_sum]
      exact sq (x k)),Finset.sum_comm]
    simp only [dot,Finset.sum_mul]
  apply le_of_mul_le_mul_left _ hp
  rw [hse,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul (hl a) (hu a) (abs_nonneg _) (mul_nonneg hx (hnn a))

theorem width {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} (hv : lengthSq v ≤ 1)
    {c w : Fin 4 → ℝ} (hw : ∀ a, |project p v a-c a| ≤ w a) (i : Fin 11)
    (hc : speed (Archive.tangent (complete p c) i) ≤ 2) {n : Fin 4 → ℝ}
    (hn : ∀ a, speed (fun k => lift p i k a) ≤ n a) :
    angle (completed p (project p v) i) (completed p c i) ≤ ∑ a, n a*w a := by
  refine le_trans ?_ (speed_mul_sum (A:=fun k a => lift p i k a) hw hn)
  apply le_of_sq_le_sq _ (show 0 ≤ speed _ from Real.sqrt_nonneg _)
  rw [speed_sq]
  exact center_movement hp hv i hc

theorem project_sub (p : Entry) (u v : Fin 19 → ℝ) (a : Fin 4) :
    project p (fun k => u k-v k) a = project p u a-project p v a := by
  simp only [project,mul_sub,Finset.sum_sub_distrib]

theorem endpoint_width {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} (hv : lengthSq v ≤ 1)
    {c w : Fin 4 → ℝ} (hw : ∀ a, |project p v a-c a| ≤ w a)
    (hi : speed (Archive.tangent (complete p c) p.i) ≤ 2)
    (hj : speed (Archive.tangent (complete p c) p.j) ≤ 2) :
    angle (Archive.chart 1 v p.i) (completed p c p.i) ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 ∧
    angle (Archive.chart 1 v p.j) (completed p c p.j) ^ 2 ≤ w 2 ^ 2 + w 3 ^ 2 := by
  let u := fun k => v k - complete p c k
  have he (i : Fin 11) (k : Fin 3) :
      Archive.tangent v i k - Archive.tangent (complete p c) i k = Archive.tangent u i k := by
    simp only [Archive.tangent,u,mul_sub,Finset.sum_sub_distrib]
  have h (a) : project p u a ^ 2 ≤ w a ^ 2 := by
    rw [show project p u a = project p v a - c a by
        unfold u;rw [project_sub,project_complete hp]]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw a) 2
  constructor
  · refine (angle_chart _ _ _ (speed_bound hv p.i) hi).trans ?_
    simp only [he,left_sq hp]
    exact add_le_add (h 0) (h 1)
  · refine (angle_chart _ _ _ (speed_bound hv p.j) hj).trans ?_
    simp only [he,right_sq hp]
    exact add_le_add (h 2) (h 3)

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.width
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.endpoint_width
/-! The quadratic minorant used in the actual completion checker. This
can be applied at any four-dimensional Cartesian subbox, independently
of the choice of midpoint or of any search heuristic. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def dm (p : Entry) (a b : Fin 4) := K p a b - if a=b then lambda else 0
def line (p : Entry) (x : Fin 4 → ℝ) (a : Fin 4) := ∑ b, dm p a b*x b
def bill (p : Entry) (center widths : Fin 4 → ℝ) :=
  ∑ a, (center a * line p center a - 2*|line p center a| * widths a)

theorem line_formula (p : Entry) (x : Fin 4 → ℝ) (a : Fin 4) :
    line p x a = (∑ b, K p a b*x b) - lambda*x a := by
  simp [line,dm,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem line_cost (p : Entry) (x : Fin 4 → ℝ) :
    (∑ a, x a * line p x a) = price p x - lambda*(∑ a, x a^2) := by
  simp only [line_formula,mul_sub,Finset.sum_sub_distrib,price,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem line_nonneg {p : Entry} (hp : KL.valid p) (x : Fin 4 → ℝ) :
    0 ≤ (∑ a, x a * line p x a) := by
  rw [line_cost]
  exact sub_nonneg.mpr (shifted_PSD hp x)

theorem line_inner {p : Entry} (hp : KL.valid p) (u v : Fin 4 → ℝ) :
    (∑ a, u a * line p v a) =
      (∑ h, complete p u h * complete p v h) - ∑ a, u a*(lambda*v a) := by
  rw [inner_cost,project_complete hp]
  simp only [line_formula,mul_sub,Finset.sum_sub_distrib]

theorem line_symm {p : Entry} (hp : KL.valid p) (u v : Fin 4 → ℝ) :
    (∑ a, u a * line p v a) = (∑ a, v a * line p u a) := by
  rw [line_inner hp,line_inner hp]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem line_sub (p : Entry) (x y : Fin 4 → ℝ) (a : Fin 4) :
    line p (fun k => x k-y k) a = line p x a-line p y a := by
  simp only [line,mul_sub,Finset.sum_sub_distrib]

theorem linear_support {p : Entry} (hp : KL.valid p) (x y : Fin 4 → ℝ) :
    (∑ a, (x a * line p x a + 2 * (y a - x a) * line p x a)) ≤
      ∑ a, y a * line p y a := by
  have h := line_nonneg hp (fun k => y k-x k)
  simp only [line_sub,sub_mul,mul_sub,Finset.sum_sub_distrib] at h
  rw [line_symm hp x y] at h
  simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
  linarith only [h]

theorem bill_le {p : Entry} (hp : KL.valid p) (y c w : Fin 4 → ℝ)
    (hbox : ∀ a, |y a - c a| ≤ w a) :
    lambda*(∑ a, y a^2) + bill p c w ≤ price p y := by
  have hs := linear_support hp c y
  rw [line_cost] at hs
  rw [add_comm,← le_sub_iff_add_le]
  refine le_trans ?_ hs
  refine Finset.sum_le_sum fun a _ => ?_
  have hb := mul_le_mul_of_nonneg_left (hbox a) (abs_nonneg (line p c a))
  have hn := neg_le_abs ((line p c a)*(y a-c a))
  rw [abs_mul] at hn
  linarith only [hb,hn]

def residual (p : Entry) (v : Fin 19 → ℝ) (y : Fin 4 → ℝ) (i : Fin 11) (k : Fin 3) :=
  Archive.tangent v i k - ∑ a, lift p i k a*y a

theorem spent {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} {y c w : Fin 4 → ℝ}
    (he : project p v = y) (hbox : ∀ a, |y a - c a| ≤ w a)
    {raw residualLower : ℝ} (hr : raw ≤ ∑ a, y a ^ 2)
    (hm : residualLower ≤ ∑ i, ∑ k, residual p v y i k ^ 2) :
    lambda * raw + bill p c w + lambda * residualLower ≤ lengthSq v := by
  have h1 := mul_le_mul_of_nonneg_left hr lambda_pos.le
  have h2 := mul_le_mul_of_nonneg_left hm lambda_pos.le
  unfold residual at h2
  linarith only [h1,h2,bill_le hp y c w hbox,length_split hp he]

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.bill_le
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.spent
