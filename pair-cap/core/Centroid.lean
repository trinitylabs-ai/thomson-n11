import BatchMix
/-! Physical signs for the two centroid rows of the B6H dual.
No centroid constraint or finite upper energy bound is assumed. -/
namespace Thomson.PairEdge
open Finset Thomson.Recip GridPoly.SignedFit
noncomputable section
set_option maxHeartbeats 1600000

def mass (p : Config) (k : Fin 3) := ∑ i, p i k
def ydot (p : Config) (i : Site) := dot (mass p) (p i)

theorem flip (f : Site → Site → ℝ) :
    ∑ i, ∑ j ∈ other i, f i j = ∑ i, ∑ j ∈ other i, f j i := by
  simp only [no_diag, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [ne_comm]

theorem mass_zero {p : Config} (s : OnUnitSphere p) (st : Stationary p) (b : Bounded p) :
    ∑ i, ∑ j ∈ other i, ydot p i * Fr (angle p i j) = 0 := by
  have hf := flip (fun i j => ydot p j * Cap3.Fr3 (angle p i j))
  have he (i j : Site) : angle p j i = angle p i j := dot_comm _ _
  conv_rhs at hf => arg 2;ext i;arg 2;ext j;rw [he i j]
  have hz (i : Site) : (∑ j ∈ other i, (ydot p j - ydot p i * angle p i j) *
      Cap3.Fr3 (angle p i j)) = 0 := axis_zero s st (mass p) i
  have hh := sum_congr (show (univ : Finset Site) = univ from rfl) fun i _ => hz i
  simp only [sub_mul,sum_sub_distrib,sum_const,nsmul_zero] at hh
  rw [hf] at hh
  have hr (i j : Site) (hj : j ∈ other i) :
      ydot p i * Fr (angle p i j) =
      2 * (ydot p i * Cap3.Fr3 (angle p i j) -
        ydot p i * angle p i j * Cap3.Fr3 (angle p i j)) := by
    have h := Cap3.sub_one_mul_Fr3
      ((b i j (mem_erase.mp hj).1.symm).trans_lt (by norm_num : (29:ℝ)/50 < 1))
    change (1-angle p i j) * Cap3.Fr3 (angle p i j) = 1 / 2 * Fr (angle p i j) at h
    linear_combination -2 * ydot p i * h
  refine (sum_congr rfl fun i _ => sum_congr rfl (hr i)).trans ?_
  simp only [← mul_sum, sum_sub_distrib] at hh ⊢
  rw [hh, mul_zero]

theorem ydot_eq (p : Config) (i : Site) : ydot p i = ∑ j, angle p i j := by
  rw [ydot,dot_comm]
  simp only [dot,mass,angle,mul_sum]
  rw [sum_comm]

theorem mass_sq {p : Config} (s : OnUnitSphere p) :
    ∑ k, (mass p k)^2 = 11 + 110 * mean p id := by
  have h : (∑ k, (mass p k)^2) = ∑ i, ydot p i := by
    simp only [pow_two,ydot,dot]
    conv_rhs => rw [sum_comm]
    simp only [← mul_sum]
    rfl
  rw [h]
  simp_rw [ydot_eq]
  have e := Neighbor.with_diag (angle p) (dot_unit s) id rfl
  change (∑ i, ∑ j, angle p i j) = 110 * (1/10 + mean p id) at e
  linarith only [e]

theorem mass_abs {p : Config} (s : OnUnitSphere p) (i : Site) (u : ℝ) (hu : 0 < u) :
    |ydot p i| ≤ (u + (11 + 110 * mean p id)/u)/2 := by
  have hh (v : ℝ) : 0 ≤ 11 + 110 * mean p id - 2*v*ydot p i + v^2 := by
    have he (k : Fin 3) :
        (mass p k - v * p i k)^2 =
        (mass p k)^2 - 2*v*(mass p k*p i k) + v^2*(p i k)^2 := by ring
    have ht := sum_nonneg (s := univ) fun k _ => sq_nonneg (mass p k - v * p i k)
    simp_rw [he] at ht
    rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum, s i, mass_sq s,mul_one] at ht
    exact ht
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← sub_le_iff_le_add',le_div_iff₀ hu]
  rcases le_total 0 (ydot p i) with h|h
  · rw [abs_of_nonneg h]; linarith only [hh u]
  · rw [abs_of_nonpos h]; linarith only [hh (-u)]

def cent (p : Config) :=
  (∑ i, ∑ j ∈ other i, ydot p i * q1 (angle p i j)) / 110

theorem centroid {p : Config} (s : OnUnitSphere p) (st : Stationary p) (h : Bounded p)
    (u : ℝ) (hu : 0 < u) : |cent p| ≤ e1/2*(u+11/u) + e1*55/u*mean p id := by
  have hb (i j : Site) (hj : j ∈ other i) :
      |ydot p i * (q1 (angle p i j)-Fr (angle p i j))| ≤
        (u + (11 + 110 * mean p id)/u)/2 * e1 := by
    rw [abs_mul]
    have hx := (fit (dot_bounds (s i) (s j)).1 (h _ _ (mem_erase.mp hj).1.symm)).1
    exact mul_le_mul (mass_abs s i u hu) hx (abs_nonneg _) ((abs_nonneg _).trans (mass_abs s i u hu))
  have he : cent p =
      (∑ i, ∑ j ∈ other i, ydot p i * (q1 (angle p i j)-Fr (angle p i j)))/110 := by
    simp only [cent,mul_sub,sum_sub_distrib,mass_zero s st h,sub_zero]
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 110), div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hb i))).trans ?_
  simp only [sum_const,other_card,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

end
end Thomson.PairEdge
#print axioms Thomson.PairEdge.centroid
