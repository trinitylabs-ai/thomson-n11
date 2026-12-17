import ShellPhysicalKLCharge
/-! Scalar Bernstein basis identities. The generated metadata has already
been checked as an integer table. The identity below is over ℝ and works
coefficientwise for any polynomial of degree at most twenty. -/
namespace Thomson.PackedShell
open Finset
noncomputable section
set_option maxHeartbeats 1700000

def basis (n : ℕ) (x : ℝ) (j : ℕ) :=
  x ^ j * (1-x) ^ (n-j) * n.choose j

theorem mass (n : ℕ) (x : ℝ) : (∑ j ∈ range (n+1), basis n x j) = 1 := by
  rw [basis_sum]
  simp
  where
    basis_sum : (∑ j ∈ range (n+1), basis n x j) = (x+(1-x))^n := (add_pow _ _ _).symm

theorem basis_nn {x : ℝ} (h : x ∈ Set.Icc 0 1) (n i : ℕ) : 0 ≤ basis n x i :=
  mul_nonneg (mul_nonneg (pow_nonneg h.1 i) (pow_nonneg (sub_nonneg.mpr h.2) _))
    (Nat.cast_nonneg _)

theorem w_zero {i j : ℕ} (hi : i < 21) (hj : j < 21) (hij : i < j) :
    matrix U i j = 0 := by
  have h := weight hi hj
  rw [Nat.choose_eq_zero_of_lt hij,mul_zero] at h
  exact (Nat.mul_eq_zero.mp h).resolve_right (Nat.choose_pos (by omega : j ≤ 20)).ne'

theorem w_reduce {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : j ≤ i) :
    (20:ℕ).choose i * matrix U i j = scale * (20-j).choose (i-j) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (show j ≤ 20 by omega))
  rw [mul_assoc,weight hi hj,mul_left_comm,Nat.choose_mul h]
  ring

theorem basis_moment (x : ℝ) {j : ℕ} (hj : j < 21) :
    (∑ i ∈ range 21, basis 20 x i * (matrix U i j:ℝ)) = scale * x^j := by
  rw [← sum_range_add_sum_Ico _ (show j ≤ 21 by omega),
    sum_eq_zero (fun i hi => by
      have hz := w_zero ((mem_range.mp hi).trans hj) hj (mem_range.mp hi)
      rw [hz,Nat.cast_zero,mul_zero]),zero_add,sum_Ico_eq_sum_range]
  rw [← mul_one ((scale:ℝ)*x^j),← mass (20-j) x,mul_sum,
    show 21-j = (20-j)+1 by omega]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have he : ((20:ℕ).choose (j+k):ℝ) * matrix U (j+k) j = (scale:ℝ)*(20-j).choose k := by
    exact_mod_cast (show (20:ℕ).choose (j+k) * matrix U (j+k) j = scale*(20-j).choose k by
      rw [w_reduce (by omega) hj (by omega),Nat.add_sub_cancel_left])
  rw [basis,basis,mul_assoc _ ((20:ℕ).choose (j+k):ℝ),he,pow_add,
    show 20-(j+k) = 20-j-k by omega]
  ring

theorem basis_lower {x : ℝ} (h : x ∈ Set.Icc 0 1) {f : ℕ → ℝ} {b : ℝ}
    (hb : ∀ i < 21, b ≤ f i) :
    b ≤ ∑ i ∈ range 21, basis 20 x i * f i := by
  have h1 := sum_le_sum (s:=range 21)
    (fun i hi => mul_le_mul_of_nonneg_left (hb i (mem_range.mp hi)) (basis_nn h 20 i))
  rw [← sum_mul,show (∑ i ∈ range 21, basis 20 x i) = 1 from mass _ _,one_mul] at h1
  exact h1

theorem line_id {m n b : ℕ} {x : Bank} (hb : 0 < b)
    (hm : gain*(2*b) ≤ 2^m) (hx : Fits m n b x)
    {l : ℕ} (hl : l < n) (t : ℝ) :
    (∑ i ∈ range 21, basis 20 t i * val m (b*gain) (power m n b U x) i l) =
      scale * ∑ j ∈ range 21, t^j * val m b x j l := by
  have he (i : ℕ) (hi : i ∈ range 21) :
      val m (b*gain) (power m n b U x) i l =
      ∑ j ∈ range 21, (matrix U i j:ℝ) * val m b x j l := by
    have hi' := mem_range.mp hi
    rw [val_power hb hm hx hi' hl]
    refine sum_subset (range_mono (show i+1 ≤ 21 by omega)) fun j hj hn => ?_
    rw [w_zero hi' (mem_range.mp hj) (by simp at hn;omega),Nat.cast_zero,zero_mul]
  rw [sum_congr rfl (show ∀ i ∈ range 21, basis 20 t i *
    val m (b*gain) (power m n b U x) i l =
    ∑ j ∈ range 21, basis 20 t i * (matrix U i j:ℝ) * val m b x j l from
      fun i hi => by rw [he i hi,mul_sum];simp only [mul_assoc]),sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul,basis_moment _ (mem_range.mp hj),mul_assoc]

end
end Thomson.PackedShell
#print axioms Thomson.PackedShell.basis_moment
#print axioms Thomson.PackedShell.line_id
