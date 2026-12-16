import Matrix16
import CapCeil.Cap55Add
import CapCeil.CapHighChk2

namespace Thomson.Price13.Block
open Thomson.Cap55 Thomson.CapHigh
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
theorem pl_price (t : ℝ) : ∀ n, Pl t n = (leg n t, leg (n+1) t)
  | 0 => by simp [Pl,leg]
  | n+1 => by rw [Pl,pl_price t n]; simp only [leg]

theorem leg_one_eq (l : ℕ) : leg l 1 = 1 := by
  have h := Pl_one_fst l
  rw [pl_price] at h
  exact h

variable {n : ℕ} {l : ℕ}
theorem pos_leg (hl : l < 9) (x : Configuration n) (hx : ∀ i, dot (x i) (x i) = 1)
    (w : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, w i * w j * leg l (dot (x i) (x j)) := by
  have h := leg_wpos l (add_chk l hl) (wA_nonneg l hl) x hx w
  simp only [pev_legC,pl_price] at h
  exact h

theorem leg_le (hl : l < 9) (a b : Fin 3 → ℝ) (ha : dot a a = 1) (hb : dot b b = 1) :
    leg l (dot a b) ≤ 1 := by
  have unit (i : Fin 2) : dot (![a,b] i) (![a,b] i) = 1 := by
    fin_cases i
    · exact ha
    · exact hb
  have h := pos_leg hl ![a,b] unit ![(1:ℝ),-1]
  simp [Fin.sum_univ_two,ha,hb,leg_one_eq,Thomson.dot_comm b a] at h
  linarith

theorem columns_ok (hl : l < 9) (x : Configuration n) (hx : ∀ i, dot (x i) (x i) = 1)
    (c : Fin n → ℕ) (ts : List Column) :
    0 ≤ ∑ i, ∑ j, (totalZ (c i) (c j) ts : ℝ) * leg l (dot (x i) (x j)) := by
  induction ts with
  | nil => simp [totalZ]
  | cons t ts ih =>
    have one := pos_leg hl x hx (fun i => (t.v.getD (c i) 0:ℝ))
    have hh := add_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t.w) one) ih
    simp only [Finset.mul_sum] at hh
    simp only [totalZ,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,Finset.sum_add_distrib,mul_assoc] at hh ⊢
    exact hh

theorem kernel_ok {d : ℕ} {M : ℕ → ℕ → ℤ} (pr : ∃ w, Pass d M w)
    (hl : l < 9) (x : Configuration n) (hx : ∀ i, dot (x i) (x i) = 1)
    (c : Fin n → ℕ) (hc : ∀ i, c i < d) :
    0 ≤ ∑ i, ∑ j, (M (c i) (c j) : ℝ) * leg l (dot (x i) (x j)) := by
  obtain ⟨w,hd,he⟩ := pr
  have hpos : (0:ℝ) < w.D := by exact_mod_cast hd
  apply nonneg_of_mul_nonneg_right _ hpos
  have eq (i j : Fin n) : (w.D:ℝ) * (M (c i) (c j):ℝ) = totalZ (c i) (c j) w.vs := by
    exact_mod_cast he (c i) (hc i) (c j) (hc j)
  simp only [Finset.mul_sum,←mul_assoc,eq]
  exact columns_ok hl x hx c w.vs

theorem price_blocks (k : ℕ) (hk : k < 8) (x : Configuration n)
    (hx : ∀ i, dot (x i) (x i) = 1) :
    (∀ c : Fin n → ℕ, (∀ i, c i < 13) →
      0 ≤ ∑ i, ∑ j, (fullM k (c i) (c j) : ℝ) * leg (k+1) (dot (x i) (x j))) ∧
    (∀ c : Fin n → ℕ, (∀ i, c i < 2) →
      0 ≤ ∑ i, ∑ j, (starM k (c i) (c j) : ℝ) * leg (k+1) (dot (x i) (x j))) :=
  ⟨kernel_ok (fullok k hk) (by omega) x hx,kernel_ok (starok k hk) (by omega) x hx⟩
end Thomson.Price13.Block
#print axioms Thomson.Price13.Block.leg_le
#print axioms Thomson.Price13.Block.price_blocks
