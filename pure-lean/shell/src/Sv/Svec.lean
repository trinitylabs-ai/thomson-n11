import LocalPSD
import Mathlib.Data.Real.Sqrt

/- Only integer row checks depend on a block. A is the symmetric
   pre-shift svec numerator on the 2^72 grid. The factor is on 2^68. -/
set_option Elab.async false
namespace Svec
open LocalPSD Finset
def K : ℤ := 18446744073709551616
def R : ℤ := 13043817825332782212
def Q : ℝ := 4722366482869645213696

theorem enclosure : (R:ℝ) ≤ K * Real.sqrt (1/2) ∧
    K * Real.sqrt (1/2) ≤ (R:ℝ) + 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have g := Real.sqrt_nonneg ((1:ℝ)/2)
  unfold K R
  push_cast
  constructor <;> nlinarith only [h,g]

theorem ends (a b r t : ℝ) (lo : r ≤ t) (hi : t ≤ r+1) :
    |a*t-b| ≤ max |a*r-b| |a*(r+1)-b| := by
  have h₀ : |a*r-b| ≤ max |a*r-b| |a*(r+1)-b| := le_max_left _ _
  have h₁ : |a*(r+1)-b| ≤ max |a*r-b| |a*(r+1)-b| := le_max_right _ _
  obtain ⟨l₀,u₀⟩ := abs_le.mp h₀
  obtain ⟨l₁,u₁⟩ := abs_le.mp h₁
  rcases le_total 0 a with h|h
  · exact abs_le.mpr ⟨l₀.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left lo h) _),
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hi h) _).trans u₁⟩
  · exact abs_le.mpr ⟨l₁.trans (sub_le_sub_right (mul_le_mul_of_nonpos_left hi h) _),
        (sub_le_sub_right (mul_le_mul_of_nonpos_left lo h) _).trans u₀⟩

variable {n k : Nat}

def total (f : Fin n → ℤ) := ((List.finRange n).map f).sum
theorem cast_total (f : Fin n → ℤ) : (total f : ℝ) = ∑ i, (f i : ℝ) := by
  unfold total
  rw [← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange]
  simp

def prod (L : Fin n → Fin k → ℤ) (i j : Fin n) : ℤ :=
  total fun t => L i t * L j t

def cost (A : Fin n → Fin n → ℤ) (L : Fin n → Fin k → ℤ) (i j : Fin n) : ℤ :=
  let z := A i j
  let b := prod L i j
  if i = j then |z*K-b| else max |z*R-b| |z*(R+1)-b|

noncomputable def phys (A : Fin n → Fin n → ℤ) (i j : Fin n) : ℝ :=
  A i j * (if i = j then 1 else Real.sqrt (1/2)) / Q

theorem cost_bound (A : Fin n → Fin n → ℤ) (L : Fin n → Fin k → ℤ) (i j : Fin n) :
    |(Q*K) * phys A i j - gram (fun i t => (L i t : ℝ)) i j| ≤ (cost A L i j : ℝ) := by
  have hp : (prod L i j : ℝ) = gram (fun i t => (L i t : ℝ)) i j := by
    unfold prod gram
    rw [cast_total]
    simp
  rw [← hp]
  unfold phys cost
  dsimp only
  by_cases eq : i = j
  · rw [if_pos eq, if_pos eq]
    push_cast
    apply le_of_eq
    congr 2
    unfold Q
    ring
  · rw [if_neg eq, if_neg eq]
    push_cast
    rw [show Q * (K:ℝ) * ((A i j:ℝ) * Real.sqrt (1/2) / Q) =
        (A i j:ℝ) * (K * Real.sqrt (1/2)) by unfold Q; ring]
    exact ends _ _ _ _ enclosure.1 enclosure.2

theorem sound (A : Fin n → Fin n → ℤ) (L : Fin n → Fin k → ℤ) (d : Fin n → ℤ)
    (sym : ∀ i j, A i j = A j i)
    (rows : ∀ i, total (cost A L i) ≤ d i * K) (x : Fin n → ℝ) :
    0 ≤ quad (phys A) x + ∑ i, (d i : ℝ) / Q * x i ^ 2 := by
  have hs : ∀ i j, (cost A L i j : ℝ) = (cost A L j i : ℝ) := by
    intro i j
    have hp : prod L i j = prod L j i := by
      unfold prod
      congr 1
      funext t
      exact mul_comm _ _
    unfold cost
    dsimp only
    rw [sym i j, hp]
    by_cases he : i = j
    · subst i; rfl
    · rw [if_neg he, if_neg (Ne.symm he)]
  have hb : ∀ i, (∑ j, (cost A L i j : ℝ)) ≤ (d i:ℝ)*K := by
    intro i
    rw [← cast_total]
    exact_mod_cast rows i
  have h := repaired (fun i j => Q * K * phys A i j) (fun i t => (L i t:ℝ))
    (fun i j => (cost A L i j:ℝ)) (fun i => (d i:ℝ)*K) hs (cost_bound A L) hb x
  apply nonneg_of_mul_nonneg_right _ (show 0 < Q*(K:ℝ) by norm_num [K,Q])
  rw [mul_add]
  unfold quad at *
  simp only [mul_sum]
  refine le_of_le_of_eq h (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by unfold Q; ring

#print axioms enclosure
#print axioms sound
end Svec
