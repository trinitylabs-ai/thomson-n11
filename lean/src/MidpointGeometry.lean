import GraphDistance

namespace Thomson.DelaunayDistance
open Finset

def CoverCos {V : Type*} (p : V → Site) (v : ℝ) : Prop :=
  ∀ y : Site, dot3 y y = 1 → ∃ k, v ≤ dot3 y (p k)

theorem pairSumSq (a b : Site) :
    dot3 (fun j => a j + b j) (fun j => a j + b j) = dot3 a a + 2 * dot3 a b + dot3 b b := by
  simp only [dot3, Fin.sum_univ_three]; ring

theorem symmetric3 (a b : Site) : dot3 a b = dot3 b a := by
  simp only [dot3, Fin.sum_univ_three]; ring

/-- A true spherical covering bound supplies the required site. The antipodal
case has zero pair sum and uses the triangle inequality through any site. -/
theorem from_actual_midpoint {V : Type*} [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    (p : V → Site) (unit : ∀ i, dot3 (p i) (p i) = 1)
    (M v : ℝ) (hm : M < 1) (hv : 0 < v)
    (cap : ∀ i j, i ≠ j → dot3 (p i) (p j) ≤ M)
    (hull : IncludesStrictlyExposedPairs G p) (cover : CoverCos p v) (i j : V) :
    dot3 (p i) (p j) ≤ min (1 - (G.dist i j : ℝ)*(1-M))
      ((2-(G.dist i j : ℝ)*(1-M))^2/(2*v^2)-1) := by
  have hf := cap_hop G conn p unit M hm cap hull
  have hfij := hf i j
  apply le_min (by linarith)
  let a : Site := fun h => p i h + p j h
  let d := dot3 (p i) (p j)
  let s := Real.sqrt (2*(1+d))
  have asq : dot3 a a = 2*(1+d) := by
    rw [show dot3 a a = dot3 (p i) (p i) + 2*dot3 (p i) (p j) + dot3 (p j) (p j) from pairSumSq _ _,
      unit i,unit j]
    dsimp [d]; ring
  have hnon : 0 ≤ dot3 a a := Finset.sum_nonneg (fun k _ => mul_self_nonneg (a k))
  have hrad : 0 ≤ 2*(1+d) := by linarith
  have sq : s^2 = 2*(1+d) := Real.sq_sqrt hrad
  have sd : -1 ≤ d := by linarith
  by_cases hz : s = 0
  · have hd : d = -1 := by rw [hz] at sq; linarith
    change d ≤ _
    rw [hd]
    have den : 0 < 2*v^2 := by positivity
    linarith [div_nonneg (sq_nonneg (2-(G.dist i j : ℝ)*(1-M))) den.le]
  have hs : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  let y : Site := fun h => a h / s
  have yy : dot3 y y = 1 := by
    have mm : dot3 y y = dot3 a a / s^2 := by
      simp only [dot3, y, Fin.sum_univ_three]
      field_simp [hz] <;> ring
    rw [mm, asq, ← sq, div_self (ne_of_gt (sq_pos_of_pos hs))]
  obtain ⟨k, hk⟩ := cover y yy
  have scaleDot (b : Site) : dot3 y b * s = dot3 a b := by
    unfold dot3
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    change (a h / s * b h) * s = a h * b h
    calc
      _ = (a h / s * s) * b h := by ac_rfl
      _ = _ := by rw [div_mul_cancel₀ _ hz]
  have mix : dot3 y (p k) * s = dot3 (p i) (p k) + dot3 (p k) (p j) := by
    rw [scaleDot, symmetric3 (p k) (p j)]
    simp only [dot3, a, add_mul, Finset.sum_add_distrib]
  have line := mul_le_mul_of_nonneg_right hk hs.le
  have hops : (G.dist i j : ℝ) ≤ (G.dist i k : ℝ) + (G.dist k j : ℝ) := by
    exact_mod_cast (conn.dist_triangle (u := i) (v := k) (w := j))
  have times := mul_le_mul_of_nonneg_right hops (show 0 ≤ 1 - M by linarith)
  have hj := hf k j
  have hi := hf i k
  have hreach : s * v ≤ 2 - (G.dist i j : ℝ)*(1-M) := by
    rw [mix] at line
    rw [add_mul] at times
    linarith [mul_comm s v]
  change d ≤ (2-(G.dist i j : ℝ)*(1-M))^2/(2*v^2)-1
  exact midpoint_cap hv sd hreach

#print axioms from_actual_midpoint
end Thomson.DelaunayDistance
