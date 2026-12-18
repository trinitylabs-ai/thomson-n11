import Frame731Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
A rank-independent choice of the aligning pose, with the same array
convention as Thomson.lin. Maximize the cross trace on O(3). The two
variations used below are reflections and rational plane rotations.
-/
namespace Thomson.R731
noncomputable section
open Finset
private abbrev frM := Fin 3 → Fin 3 → ℝ
private def frO (B : frM) : Prop :=
  ∀ k l, (∑ i, B i k * B i l) = if k = l then 1 else 0
private def frOne : frM := fun i j => if i = j then 1 else 0
private def frMul (A B : frM) : frM := fun i j => ∑ k, A i k * B k j
private def frTrace (A : frM) : ℝ := ∑ i, A i i
private def frBest (C : frM) : Prop :=
  ∀ U, frO U → frTrace (frMul U C) ≤ frTrace C

private theorem fr_compact : IsCompact {B | frO B} := by
  have hc : IsClosed {B | frO B} := by
    simp only [frO, Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := fun _ _ => (-1:ℝ)) (b := fun _ _ => 1)).of_isClosed_subset hc ?_
  intro B hB
  have hsq (i j : Fin 3) : B i j ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ k, B k j ^ 2 :=
        single_le_sum (fun k _ => sq_nonneg (B k j)) (mem_univ i)
      _ = 1 := by simpa [sq] using hB j j
  exact ⟨fun i j => by change -1 ≤ B i j; nlinarith only [hsq i j, sq_nonneg (B i j + 1)],
    fun i j => by change B i j ≤ 1; nlinarith only [hsq i j, sq_nonneg (B i j - 1)]⟩

private theorem fr_mul_ortho {A B : frM} (ha : frO A) (hb : frO B) : frO (frMul A B) := by
  intro k l
  rw [← hb k l]
  simp only [frMul, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ m, A m i * A m j) * (B i k * B j l) := by
      simp only [sum_mul]
      refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
      ring
    _ = _ := by unfold frO at ha; simp [ha, ite_mul]

private theorem fr_mul_assoc (A B C : frM) : frMul (frMul A B) C = frMul A (frMul B C) := by
  funext i j
  simp only [frMul, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

private theorem fr_max_pose (M : frM) : ∃ B, frO B ∧ frBest (frMul B M) := by
  have h : frO frOne := by
    intro k l
    simp [frOne]
    exact if_congr eq_comm rfl rfl
  have hc : Continuous (fun B => frTrace (frMul B M)) := by
    unfold frTrace frMul
    fun_prop
  obtain ⟨B, hB, hm⟩ := fr_compact.exists_isMaxOn ⟨frOne,h⟩ hc.continuousOn
  refine ⟨B,hB,fun U hu => ?_⟩
  rw [← fr_mul_assoc]
  exact hm (fr_mul_ortho hu hB)

private theorem fr_reflect_psd {C : frM} (hm : frBest C) (v : Fin 3 → ℝ) :
    0 ≤ ∑ k, ∑ l, v k * v l * C k l := by
  let n := ∑ i, v i ^ 2
  by_cases hz : 0 < n
  · let a := 2/n
    have ha : 0 < a := div_pos (by norm_num) hz
    have hn : a*n = 2 := div_mul_cancel₀ _ hz.ne'
    let U : frM := fun i j => frOne i j - a*v i*v j
    have hu : frO U := by
      intro k l
      have hq : (∑ i, a*v i*v k * (a*v i*v l)) = a*v k*v l * (a*n) := by
        unfold n
        simp only [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring
      simp only [U, sub_mul, mul_sub, sum_sub_distrib]
      rw [hq, hn]
      simp [frOne, ite_mul, mul_ite]
      rw [show (if l = k then (1:ℝ) else 0) = (if k = l then 1 else 0) from
        if_congr eq_comm rfl rfl]
      ring
    have ht : frTrace (frMul U C) = frTrace C - a * (∑ k, ∑ l, v k * v l * C k l) := by
      simp only [frTrace, frMul, U, sub_mul, sum_sub_distrib, frOne, ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, if_true]
      congr 1
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      ring
    have h := hm U hu
    rw [ht] at h
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_zero]
    linarith only [h]
  · have hv (i : Fin 3) : v i = 0 := by
      have hi : v i ^ 2 ≤ n :=
        single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)
      nlinarith
    simp [hv]

private theorem fr_two_rows (f g : Fin 3 → ℝ) (k l : Fin 3) (hne : k ≠ l)
    (h : ∀ i, i ≠ k → i ≠ l → f i = g i) :
    (∑ i, f i) = (∑ i, g i) + (f k - g k) + (f l - g l) := by
  have hx (i : Fin 3) :
      f i = g i + (if i = k then f k - g k else 0) + (if i = l then f l - g l else 0) := by
    by_cases hi : i = k
    · subst i; simp [hne]
    by_cases hj : i = l
    · subst i; simp [hi]
    simp [hi, hj, h i hi hj]
  calc
    _ = ∑ i, (g i + (if i = k then f k - g k else 0) + (if i = l then f l - g l else 0)) :=
      sum_congr rfl fun i _ => hx i
    _ = _ := by simp [sum_add_distrib]

private theorem fr_rotation {C : frM} (hm : frBest C) (k l : Fin 3) (hne : k ≠ l)
    (c s : ℝ) (hu : c^2 + s^2 = 1) :
    c * (C k k + C l l) + s * (C l k - C k l) ≤ C k k + C l l := by
  let U : frM := fun i j =>
    if i = k then c * frOne k j + s * frOne l j
    else if i = l then c * frOne l j - s * frOne k j
    else frOne i j
  have ho : frO U := by
    intro x y
    have h := fr_two_rows (fun i => U i x * U i y) (fun i => frOne i x * frOne i y)
      k l hne (by intro i hi hj; simp only [U, if_neg hi, if_neg hj])
    have hd : (∑ i, frOne i x * frOne i y) = if x = y then 1 else 0 := by
      simp [frOne]
      exact if_congr eq_comm rfl rfl
    rw [h, hd]
    simp only [U, if_true, if_neg hne.symm]
    have hz := congrArg (fun z => z * (frOne k x * frOne k y + frOne l x * frOne l y)) hu
    dsimp only at hz
    linarith only [hz]
  have ht := fr_two_rows (fun i => frMul U C i i) (fun i => C i i)
    k l hne (by intro i hi hj; simp [frMul, U, hi, hj, frOne, ite_mul])
  have hrowK : frMul U C k k = c * C k k + s * C l k := by
    simp [frMul, U, frOne, add_mul, mul_ite, ite_mul, sum_add_distrib]
  have hrowL : frMul U C l l = c * C l l - s * C k l := by
    simp [frMul, U, hne.symm, frOne, sub_mul, mul_ite, ite_mul, sum_sub_distrib]
  dsimp only at ht
  rw [hrowK,hrowL] at ht
  have h := hm U ho
  unfold frTrace at h
  linarith only [ht, h]

private theorem fr_scalar (x y : ℝ)
    (h : ∀ c s : ℝ, c^2 + s^2 = 1 → c*x + s*y ≤ x) : y = 0 := by
  have hx : 0 < x + 1 := by linarith only [h (-1) 0 (by norm_num)]
  let t := y / (x+1)
  have ht : t * (x+1) = y := div_mul_cancel₀ _ hx.ne'
  have hd : 0 < 1 + t^2 := by linarith only [sq_nonneg t]
  have hh := h ((1-t^2)/(1+t^2)) (2*t/(1+t^2)) (by field_simp; ring)
  field_simp at hh
  rw [← ht] at hh
  have hz : t = 0 := by nlinarith only [hh]
  rw [← ht, hz, zero_mul]

private theorem fr_symm {C : frM} (hm : frBest C) (k l : Fin 3) : C k l = C l k := by
  by_cases h : k = l
  · rw [h]
  exact (sub_eq_zero.mp (fr_scalar _ _ (fr_rotation hm k l h))).symm

/-- Every pair of 11-by-3 arrays admits a common orthogonal action on
the first array with symmetric positive semidefinite cross frame. -/
theorem fr_pose (X R : Fin 11 → Fin 3 → ℝ) :
    ∃ B : Fin 3 → Fin 3 → ℝ,
      (∀ k l, (∑ i, B i k * B i l) = if k = l then 1 else 0) ∧
      (let Y := fun i k => ∑ l, B k l * X i l
       (∀ k l, (∑ i, Y i k * R i l) = ∑ i, Y i l * R i k) ∧
       (∀ v : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, v k * v l * (∑ i, Y i k * R i l))) := by
  let M : frM := fun k l => ∑ i, X i k * R i l
  obtain ⟨B, hB, hm⟩ := fr_max_pose M
  let C : frM := fun k l => ∑ i, (∑ j, B k j * X i j) * R i l
  have he : frMul B M = C := by
    funext k l
    simp only [C, frMul, M, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  rw [he] at hm
  exact ⟨B, hB, fr_symm hm, fr_reflect_psd hm⟩

end
end Thomson.R731
#print axioms Thomson.R731.fr_pose
