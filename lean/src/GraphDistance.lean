import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Numerical graph data supply distances, a pair cap and a covering cosine. This file
proves the analytic transfer for the graph actually used by a realization. -/
namespace Thomson.DelaunayDistance
open Finset

/-- If every nonedge can be replaced with two shorter-cost segments, the graph distance
times the minimum edge cost is a lower bound for each direct segment cost. -/
theorem hop_lower {V : Type*} [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    (c : V → V → ℝ) (e : ℝ) (he : 0 ≤ e)
    (diag : ∀ i, c i i = 0) (pos : ∀ i j, i ≠ j → 0 < c i j)
    (edge : ∀ i j, G.Adj i j → e ≤ c i j)
    (split : ∀ i j, i ≠ j → ¬ G.Adj i j →
      ∃ k, i ≠ k ∧ k ≠ j ∧ c i k + c k j ≤ c i j) :
    ∀ i j, (G.dist i j : ℝ) * e ≤ c i j := by
  classical
  intro x y
  by_contra! hbad
  let bad : Finset (V × V) := univ.filter fun z => c z.1 z.2 < (G.dist z.1 z.2 : ℝ) * e
  have hmem (i j : V) : (i,j) ∈ bad ↔ c i j < (G.dist i j : ℝ) * e := by simp [bad]
  obtain ⟨⟨i,j⟩, h, hmin⟩ := bad.exists_min_image (fun z => c z.1 z.2) ⟨(x,y),(hmem x y).2 hbad⟩
  have hlt := (hmem i j).1 h
  have hne : i ≠ j := by
    intro hh
    subst j
    simpa [SimpleGraph.dist_self, diag] using hlt
  have hnedge : ¬G.Adj i j := by
    intro a
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr a, Nat.cast_one, one_mul] at hlt
    exact (not_lt_of_ge (edge i j a)) hlt
  obtain ⟨k, hik, hkj, hs⟩ := split i j hne hnedge
  have small (a b : V) (hlt' : c a b < c i j) : (G.dist a b : ℝ) * e ≤ c a b := by
    by_contra! h'
    exact (not_lt_of_ge (hmin (a,b) ((hmem a b).2 h'))) hlt'
  have aa := small i k (by linarith [pos k j hkj])
  have bb := small k j (by linarith [pos i k hik])
  have tri : (G.dist i j : ℝ) ≤ (G.dist i k : ℝ) + (G.dist k j : ℝ) := by
    exact_mod_cast (conn.dist_triangle (u := i) (v := k) (w := j))
  have tt := mul_le_mul_of_nonneg_right tri he
  linarith [show ((G.dist i k : ℝ) + (G.dist k j : ℝ)) * e =
     (G.dist i k : ℝ) * e + (G.dist k j : ℝ) * e by ring]

abbrev Site := Fin 3 → ℝ
def dot3 (p q : Site) : ℝ := ∑ a, p a * q a

/-- Any triangulation of the convex hull includes a pair if the sum of the two unit
sites strictly exposes it. This hypothesis explicitly permits ties on nonsimplicial faces. -/
def IncludesStrictlyExposedPairs {V : Type*} (G : SimpleGraph V) (p : V → Site) : Prop :=
  ∀ i j, i ≠ j →
    (∀ k, i ≠ k → k ≠ j → dot3 (p i) (p k) + dot3 (p k) (p j) < 1 + dot3 (p i) (p j)) →
    G.Adj i j

theorem cap_hop {V : Type*} [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    (p : V → Site) (unit : ∀ i, dot3 (p i) (p i) = 1) (M : ℝ) (hm : M < 1)
    (cap : ∀ i j, i ≠ j → dot3 (p i) (p j) ≤ M) (hull : IncludesStrictlyExposedPairs G p) :
    ∀ i j, (G.dist i j : ℝ) * (1 - M) ≤ 1 - dot3 (p i) (p j) := by
  classical
  apply hop_lower G conn (fun i j => 1 - dot3 (p i) (p j)) (1-M) (by linarith)
  · intro i; simp [unit]
  · intro i j n; linarith [cap i j n]
  · intro i j edge; linarith [cap i j edge.ne]
  · intro i j n ne
    have ho := mt (hull i j n) ne
    push_neg at ho
    obtain ⟨k, a, b, wk⟩ := ho
    exact ⟨k,a,b,by linarith⟩

/-- Scalar endpoint calculation for the normalized pair midpoint. The witness condition is
the geometric consequence of a spherical covering radius with positive covering cosine. -/
theorem midpoint_cap {t D v : ℝ} (hc : 0 < v) (hd : -1 ≤ t)
    (reach : Real.sqrt (2*(1+t))*v ≤ 2-D) :
    t ≤ (2-D)^2/(2*v^2)-1 := by
  have ht : 0 ≤ 2*(1+t) := by linarith
  have ha : 0 ≤ Real.sqrt (2*(1+t))*v := mul_nonneg (Real.sqrt_nonneg _) hc.le
  have hsq := mul_self_le_mul_self ha reach
  have hroot := Real.sq_sqrt ht
  have ha2 : (Real.sqrt (2*(1+t))*v)^2 = 2*(1+t)*v^2 := by rw [mul_pow,hroot]
  have hf : (t+1)*(2*v^2) ≤ (2-D)^2 := by nlinarith [hsq,ha2]
  have den : 0 < 2*v^2 := by positivity
  linarith [(le_div_iff₀ den).2 hf]

#print axioms hop_lower
#print axioms cap_hop
#print axioms midpoint_cap
end Thomson.DelaunayDistance
