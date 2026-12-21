import GraphStarSquares
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Average
open Finset
theorem gather {ι : Type} (v : Finset ι) (F : ι → Kernel) (h : ∀ i ∈ v, Columns (F i)) :
    Columns (fun i j => ∑ u ∈ v, F u i j) := by
  classical
  induction v using Finset.induction_on with
  | empty => exact (Columns.vec (fun _ => 0)).transport (by simp)
  | @insert u v huv ih =>
    exact ((h u (by simp)).plus (ih (by intro a ha; exact h a (by simp [ha])))).transport
      (by intro i j; rw [Finset.sum_insert huv])

def T := Global.cheb
theorem atCos (a : ℝ) (i : ℕ) : T (Real.cos a) i = Real.cos (i*a) := by
  unfold T
  induction i using Nat.twoStepInduction with
  | zero => simp [Global.cheb]
  | one => simp [Global.cheb]
  | more k h g =>
    rw [Global.cheb,g,h]
    have v := Real.cos_add (↑(k+1:ℕ)*a) a
    have w := Real.cos_sub (↑(k+1:ℕ)*a) a
    rw [show ↑(k+1:ℕ)*a+a = ↑(k+2:ℕ)*a by push_cast; ring] at v
    rw [show ↑(k+1:ℕ)*a-a = (k:ℝ)*a by push_cast; ring] at w
    linarith only [v,w]

def gap (i j : ℕ) := i-j + (j-i)
theorem mulT {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) (i j : ℕ) :
    T z (gap i j) + T z (i+j) = 2*T z i*T z j := by
  rw [← Real.cos_arccos hz.1 hz.2]
  set a := Real.arccos z
  rw [atCos,atCos,atCos,atCos,Nat.cast_add,add_mul,Real.cos_add]
  have eq : Real.cos (↑(gap i j)*a) = Real.cos (i*a-j*a) := by
    rcases le_total i j with h|h
    · rw [show gap i j = j-i by unfold gap; omega,Nat.cast_sub h,sub_mul,
        ← Real.cos_neg (↑j*a-↑i*a),neg_sub]
    · rw [show gap i j = i-j by unfold gap; omega,Nat.cast_sub h,sub_mul]
  rw [eq,Real.cos_sub]
  ring

def mean (p : Config) (f : ℝ → ℝ → ℝ) : ℝ :=
  (∑ a : Vertex, ∑ b : Vertex, if a < b then f (Z p a b) (W p a b) else 0) / 55
def μ (p : Config) (k : ℕ) := mean p (fun z w => T z k / w)
def sgn (plus : Bool) : ℤ := if plus then 1 else -1
def duo (plus : Bool) (k : ℕ) : Vec :=
  [(k,2),(gap 1 k,sgn plus),(1+k,sgn plus)]
def muCols (plus : Bool) (i j : ℕ) := duo plus (gap i j) ++ duo plus (i+j)
theorem duoRead {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) (w : ℝ) (plus : Bool) (k : ℕ) :
    Thomson.Radix.value (fun m => T z m/w) (duo plus k) =
      2*(1+(sgn plus:ℝ)*z)*T z k / w := by
  have e := mulT hz 1 k
  rw [show T z 1 = z by rfl] at e
  simp only [duo,Thomson.Radix.value,add_zero]
  push_cast
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  linear_combination (sgn plus:ℝ)*w⁻¹ * e

theorem read2 {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) (w : ℝ) (plus : Bool) (i j : ℕ) :
    Thomson.Radix.value (fun m => T z m/w) (muCols plus i j) =
      (4*(1+(sgn plus:ℝ)*z)/w)*(T z i*T z j) := by
  rw [muCols,eval_app,duoRead hz,duoRead hz]
  simp only [div_eq_mul_inv]
  linear_combination (2*(1+(sgn plus:ℝ)*z)*w⁻¹) * mulT hz i j

theorem readMean (p : Config) (v : Vec) :
    Thomson.Radix.value (μ p) v =
      mean p (fun z w => Thomson.Radix.value (fun m => T z m/w) v) := by
  induction v with
  | nil => simp [Thomson.Radix.value,mean]
  | cons a v ih =>
    obtain ⟨i,k⟩ := a
    rw [Thomson.Radix.value,ih,μ]
    simp only [mean,Thomson.Radix.value,← mul_div_assoc,← add_div,Finset.mul_sum,
      ← Finset.sum_add_distrib, mul_ite, mul_zero]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split <;> simp

theorem muPositive {p : Config} (hp : physical p Face725) (plus : Bool) :
    Columns (fun i j => Thomson.Radix.value (μ p) (muCols plus i j)) := by
  let f (a b : Vertex) : Kernel := fun i j =>
    if a < b then Thomson.Radix.value (fun m => T (Z p a b) m / W p a b) (muCols plus i j) else 0
  have g (a b : Vertex) : Columns (f a b) := by
    by_cases h : a < b
    · obtain ⟨hw,lo,hi⟩ := normalized hp h.ne
      have c : 0 ≤ 4*(1+(sgn plus:ℝ)*Z p a b)/W p a b := by
        apply div_nonneg _ hw.le
        cases plus <;> norm_num [sgn] <;> linarith only [lo,hi]
      refine ((Columns.vec (T (Z p a b))).times c).transport ?_
      intro i j
      simp only [f,if_pos h,read2 ⟨lo,hi⟩]
    · exact no_cols.transport (by intro i j; simp [f,h,closedZero])
  have e := gather univ (fun a => fun i j => ∑ b, f a b i j) (fun a _ =>
    gather univ (f a) (fun b _ => g a b))
  refine (e.times (by norm_num : (0:ℝ) ≤ 1/55)).transport ?_
  intro i j
  rw [readMean,mean]
  unfold f
  ring

theorem energy_identity (p : Config) : 55*μ p 0 = energy p := by
  simp only [μ,mean,T,Global.cheb,energy]
  rw [mul_div_cancel₀ _ (by norm_num : (55:ℝ) ≠ 0)]
  rfl
theorem absT {z : ℝ} (hz : -1 ≤ z ∧ z ≤ 1) (k : ℕ) : |T z k| ≤ 1 := by
  rw [← Real.cos_arccos hz.1 hz.2,atCos]
  exact Real.abs_cos_le_one _

theorem muBound {p : Config} (hp : physical p Face725) (k : ℕ) :
    |μ p k| ≤ energy p/55 := by
  rw [μ,mean,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 55)]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 55)
  unfold energy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro a _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro b _
  by_cases h : a < b
  · obtain ⟨hw,hz⟩ := normalized hp h.ne
    rw [if_pos h,if_pos h,abs_div,abs_of_pos hw]
    exact div_le_div_of_nonneg_right (absT hz k) hw.le
  · simp [h]

theorem scaledMu {p : Config} (hp : physical p Face725) (he : energy p ≤ comparisonU) (k : ℕ) :
    |μ p k| * 55 ≤ comparisonU :=
  (le_div_iff₀ (by norm_num : (0:ℝ) < 55)).mp
    ((muBound hp k).trans (div_le_div_of_nonneg_right he (by norm_num)))
end Average
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.scaledMu
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.muPositive
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Average.energy_identity
