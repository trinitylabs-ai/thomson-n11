import ShellPhysicalKLProfileInt
import ShellPhysicalKLSparseCore

/-! Reduce a tensor Bernstein gate to an independently paid nonconstant
profile, subdividing only the real first-coordinate polynomial. -/
namespace Thomson.PackedShell.Profile
open Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem bin_eq {i j : ℕ} (hi : i < 21) (hj : j < 21) : bin i j = i.choose j := by
  have hu := weight hj hj
  rw [Nat.choose_self,mul_one] at hu
  have hp : 0 < matrix U j j := Nat.pos_of_ne_zero (by
    intro h; rw [h,zero_mul] at hu; exact (by decide : (0:ℕ) ≠ scale) hu)
  have h : matrix U i j = matrix U j j * i.choose j := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (show j ≤ 20 by omega))
    rw [weight hi hj,←hu]; ring
  unfold bin
  rw [h,Nat.mul_div_cancel_left _ hp]

theorem half_moment (x : ℝ) {j : ℕ} (hj : j < 21) :
    (∑ i ∈ range 21, basis 20 x i * ((i.choose j:ℝ) / 2^i)) = basis 20 (x/2) j := by
  rw [← sum_range_add_sum_Ico _ (show j ≤ 21 by omega),
    sum_eq_zero (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi),Nat.cast_zero,zero_div,mul_zero]),
    zero_add,sum_Ico_eq_sum_range,show 21-j = (20-j)+1 by omega]
  conv_rhs =>
    rw [basis,show (1:ℝ)-x/2 = (x/2)+(1-x) by ring,add_pow,mul_sum,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have he : ((20:ℕ).choose (j+k):ℝ) * (j+k).choose j =
      ((20:ℕ).choose j:ℝ)*(20-j).choose k := by
    exact_mod_cast (show (20:ℕ).choose (j+k) * (j+k).choose j = (20:ℕ).choose j*(20-j).choose k by
      rw [Nat.choose_mul (show j ≤ j+k by omega),Nat.add_sub_cancel_left])
  rw [basis,mul_div_assoc',mul_assoc _ ((20:ℕ).choose (j+k):ℝ),he,pow_add,pow_add,
    show 20-(j+k) = 20-j-k by omega,div_pow,div_pow]
  ring

def eval (p : Bank) (x : ℝ) := ∑ j ∈ range 21, basis 20 x j * p j

theorem lower_half {p : Bank} {g : ℕ} (h : verifies p g = true) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : (g:ℝ) ≤ eval p (x/2) := by
  have hw (i : ℕ) (hi : i < 21) :
      (g:ℝ) ≤ ∑ j ∈ range 21, ((i.choose j:ℝ)/2^i)*(p j:ℝ) := by
    have he : 2^i*g ≤ halfSum p i := of_decide_eq_true (foldAnd_ok h i hi)
    rw [halfSum,foldPlus_eq] at he
    have hz : 2^i*g ≤ ∑ j ∈ range 21, (i.choose j)*(p j) := by
      refine he.trans_eq (sum_congr rfl fun j hj => ?_)
      rw [bin_eq hi (mem_range.mp hj)]
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^i by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range 21, (i.choose j:ℝ)*(p j:ℝ) := by exact_mod_cast hz
      _ = _ := sum_congr rfl (fun j _ => by field_simp)
  refine (basis_lower hx hw).trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm,eval]
  refine sum_congr rfl fun j hj => ?_
  rw [← half_moment x (mem_range.mp hj),sum_mul]
  simp only [mul_assoc]

theorem eval_reflect (p : Bank) (x : ℝ) : eval (reflection p) (1-x) = eval p x := by
  unfold eval
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  change basis 20 (1-x) i * (p (20-i):ℝ) = basis 20 x (20-i) * _
  rw [basis,basis,sub_sub_cancel,Nat.sub_sub_self (by omega : i ≤ 20),
    Nat.choose_symm (by omega : i ≤ 20)]
  ring

theorem univariate {p : Bank} {g : ℕ} (h : good p g = true)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : (target g:ℝ) ≤ eval p x := by
  rw [good,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  rcases le_total x (1/2) with hle | hge
  · have he := lower_half h1 (show (2*x) ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith only [hx.1],by linarith only [hle]⟩)
    rwa [show 2*x/2 = x by ring] at he
  have he := lower_half h2 (show 2*(1-x) ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith only [hx.2],by linarith only [hge]⟩)
  rwa [show 2*(1-x)/2 = 1-x by ring,eval_reflect] at he

theorem slab {a p : Bank} (h : Fits 166 9261 (2^50) a) (hp : profile a p = true)
    {i : ℕ} (hi : i < 21) {j k l : ℕ} (hj : j < 21) (hk : k < 21) (hl : l < 21) :
    (p i:ℝ) ≤ read4 a i j k l + 2^162 := by
  have he : lowerAt a i (p i) = true := foldAnd_ok hp i hi
  rw [lowerAt,Bool.and_eq_true] at he
  obtain ⟨h0,h1⟩ := he
  have hc : p i ≤ 2^165 := of_decide_eq_true h0
  have hu : under 166 441 165 21 (p i) (level3 a i) = true := h1
  have hs := under_le (by decide) hc (by decide) (fit3 h hi) hu hl (show 21*k+j < 441 by omega)
  unfold read4 val
  rw [Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]
  exact_mod_cast hs

theorem on_orthant {a p : Bank} {g : ℕ} (h : Fits 166 9261 (2^50) a) (hp : profile a p = true)
    (hg : good p g = true) {x y z t : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    (g:ℝ) ≤ price a x y z t := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale^4 by unfold scale;norm_num)
  rw [price,← eval4_id h]
  have he : (target g:ℝ) = (2:ℝ)^162 + (scale:ℝ)^4*g := by unfold target;norm_num
  apply le_of_add_le_add_left (a:=(2:ℝ)^162)
  rw [← he]
  refine (univariate hg hx).trans ?_
  unfold eval eval4
  rw [line,← one_mul ((2:ℝ)^162),← mass 20 x,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [B,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (basis_nn hx _ _)
  rw [← sub_le_iff_le_add']
  apply line_cost _ hy;intro j hj
  apply line_cost _ hz;intro k hk
  apply line_cost _ ht;intro l hl
  exact sub_le_iff_le_add.mpr (slab h hp (mem_range.mp hi) hj hk hl)
end
end Thomson.PackedShell.Profile
#print axioms Thomson.PackedShell.Profile.on_orthant
