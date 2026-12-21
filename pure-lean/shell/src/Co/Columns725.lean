import CapCeil.Cap55Add
import CapCeil.CapHighChk2
import GlobalGeometry
import Layout725

/- Finite sums of real outer products. This module does not depend on a
   graph or a permutation of its vertices. The angle identities are shared
   with the cap proof. -/
namespace Thomson.Label725
open Thomson.Sem Thomson.Recip Thomson.CapHigh
open Thomson.StarInst (V3 dot3 qreal)
open Finset
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
set_option Elab.async true

abbrev Kernel := ℕ → ℕ → ℝ
inductive Columns : Kernel → Prop where
 | vec (v : ℕ → ℝ) : Columns (fun i j => v i * v j)
 | plus {A B : Kernel} (u : Columns A) (v : Columns B) : Columns (fun i j => A i j + B i j)
 | times {A : Kernel} {c : ℝ} (h : 0 ≤ c) (u : Columns A) : Columns (fun i j => c * A i j)

theorem Columns.transport {A B : Kernel} (h : Columns A) (e : ∀ i j, A i j = B i j) :
    Columns B := by
  have t : A = B := funext fun i => funext fun j => e i j
  exact t ▸ h

theorem Columns.weight {A : Kernel} (h : Columns A) (g : ℕ → ℝ) :
    Columns (fun i j => g i * g j * A i j) := by
  induction h with
  | vec v => exact (Columns.vec (fun i => g i * v i)).transport (by intro i j; ring)
  | plus _ _ hA hB => exact (hA.plus hB).transport (by intro i j; ring)
  | times h _ ih => exact (ih.times h).transport (by intro i j; ring)

theorem Columns.total (n : ℕ) (K : ℕ → Kernel) (h : ∀ j < n, Columns (K j)) :
    Columns (fun i j => ∑ m ∈ range n, K m i j) := by
  induction n with
  | zero => exact (Columns.vec (fun _ => 0)).transport (by simp)
  | succ n ih =>
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    exact (h1.plus (h n (Nat.lt_succ_self _))).transport (by simp [sum_range_succ])

theorem poles (P : V3) (hP : dot3 P P = 1) (x : ℕ → V3)
    (hx : ∀ i, dot3 (x i) (x i) = 1) (k : ℕ) :
    Columns (fun i j => (qreal (dot3 P (x i)) (dot3 P (x j)) (dot3 (x i) (x j)) k).1) := by
  obtain ⟨A,hA,hρ⟩ := exists_axis P hP
  let ρ := 1 - dot3 P A ^ 2
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  let Z := fun i => Thomson.StarInst7.ze P A (x i) ^ k
  refine ((Columns.times (inv_nonneg.mpr hρk.le)
    ((Columns.vec (fun i => (Z i).re)).plus (Columns.vec (fun i => (Z i).im))))).transport ?_
  intro i j
  have h := Thomson.StarInst7.gram_q P A (x i) (x j) hP hA (hx i) (hx j) k
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  rw [inv_mul_eq_div,div_eq_iff hρk.ne']
  dsimp [Z,ρ]
  linarith only [h]

theorem zonal (l : ℕ) (hl : l < 9) (x : ℕ → V3) (hx : ∀ i, dot3 (x i) (x i) = 1) :
    Columns (fun i j => (Thomson.Cap55.Pl (dot3 (x i) (x j)) l).1) := by
  let E : V3 := ![0,0,1]
  have hE : dot3 E E = 1 := by simp [E, Thomson.StarInst.dot3, Fin.sum_univ_three]
  let t := fun i => dot3 E (x i)
  let K := fun m i j => (wA l m : ℝ) * (pev (gD l m) (t i) * pev (gD l m) (t j) *
        (qreal (t i) (t j) (dot3 (x i) (x j)) m).1)
  have h (m : ℕ) (hm : m < l+1) : Columns (K m) := by
    have w : 0 ≤ (wA l m : ℝ) := by exact_mod_cast wA_nonneg l hl m hm
    exact ((poles E hE x hx m).weight (fun i => pev (gD l m) (t i))).times w
  refine (Columns.total (l+1) K h).transport ?_
  intro i j
  rw [← Thomson.Cap55.pev_legC, leg_id l (add_chk l hl) (t i) (t j)]

noncomputable def second (u v t : ℝ) :=
  -1/2 + u^2/2 + v^2/2 + 3*t^2/2 - 3*u*v*t + u^2*v^2
theorem poleTwo (P : V3) (hP : dot3 P P = 1) (x : ℕ → V3)
    (hx : ∀ i, dot3 (x i) (x i) = 1) :
    Columns (fun i j => second (dot3 P (x i)) (dot3 P (x j)) (dot3 (x i) (x j))) := by
  have h := (poles P hP x hx 2).times (show (0:ℝ) ≤ 3/4 by norm_num)
  have a := Columns.vec (fun i => (1-dot3 P (x i)^2)/2)
  refine (h.plus a).transport ?_
  intro i j
  simp only [second,qreal]
  ring

end Thomson.Label725
#print axioms Thomson.Label725.poles
#print axioms Thomson.Label725.zonal
#print axioms Thomson.Label725.poleTwo
