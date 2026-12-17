import ShellPhysicalKLPlaneInt
import ShellPhysicalKLProfile
namespace Thomson.PackedShell.Plane
open Finset Profile
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def value (p : Net) (x z : ℝ) :=
  line (B x) fun i => line (B z) (fun k => (p i k:ℝ))

theorem mirror_id (p : Net) (x z : ℝ) : value (mirror p) (1-x) z = value p x z := by
  rw [value,value,line_flip,line_flip (B x)]
  exact line_congr _ fun i _ => eval_reflect (fun j => p j i) x

theorem half_value (p : Bank) (x : ℝ) :
    line (B x) (fun i => ((2^(20-i) * halfSum p i:ℕ):ℝ)) =
    2^20 * Profile.eval p (x/2) := by
  have h (i : ℕ) (hi : i ∈ range 21) :
      ((2^(20-i) * halfSum p i:ℕ):ℝ) =
        2^20 * ∑ j ∈ range 21, ((i.choose j:ℝ)/2^i)*(p j:ℝ) := by
    have hi' := mem_range.mp hi
    rw [halfSum,foldPlus_eq]
    push_cast
    rw [mul_sum,mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    rw [bin_eq hi' (mem_range.mp hj)]
    have ht : (2:ℝ)^(20-i)*2^i = 2^20 := by rw [← pow_add,Nat.sub_add_cancel (by omega : i ≤ 20)]
    rw [←ht]
    field_simp
  rw [line_congr (B x) (fun i hi => h i (mem_range.mpr hi)),line_mul]
  congr 1
  unfold line B
  simp only [mul_sum]
  rw [sum_comm,Profile.eval]
  refine sum_congr rfl fun j hj => ?_
  rw [← half_moment x (mem_range.mp hj),sum_mul]
  simp only [mul_assoc]

theorem left_id (p : Net) (x z : ℝ) : value (left p) z x = 2^20 * value p (x/2) z := by
  rw [value,value,line_flip (B (x/2)),←line_mul]
  exact line_congr _ fun i _ => half_value (fun j => p j i) x

theorem lower {t : Tree} {p : Net} {g : ℕ} (h : check p g t = true)
    {x z : ℝ} (hx : x ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) : (g:ℝ) ≤ value p x z := by
  induction t generalizing p g x z with
  | accept =>
    rw [check] at h
    apply line_cost _ hx;intro i hi
    apply line_cost _ hz;intro k hk
    exact_mod_cast (show g ≤ p i k from of_decide_eq_true (foldAnd_ok (foldAnd_ok h i hi) k hk))
  | fork l r hl hr =>
    rw [check,Bool.and_eq_true] at h
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^20 by positivity)
    rcases le_total x (1/2) with hle | hge
    · have ha := hl h.1 hz (show (2*x) ∈ Set.Icc (0:ℝ) 1 from
        ⟨by linarith only [hx.1],by linarith only [hle]⟩)
      rw [left_id,show 2*x/2 = x by ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
      exact ha
    have hb := hr h.2 hz (show 2*(1-x) ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith only [hx.2],by linarith only [hge]⟩)
    rw [left_id,show 2*(1-x)/2 = 1-x by ring,mirror_id,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hb
    exact hb

theorem packed {a p : Bank} (hf : Fits 166 441 (2^162) a) (h : inside p a = true)
    {i l : ℕ} (hi : i < 21) (hl : l < 441) : p i ≤ slot 166 (a i) l := by
  rw [inside,Bool.and_eq_true] at h
  have hp : p i ≤ 2^165 := of_decide_eq_true (foldAnd_ok h.1 i hi)
  have hs := bit_price (by decide) h.2 hi hl
  have hb : 2^165-p i < 2^166 := by omega
  rw [slot_add (n:=441) (fun j hj => by
    rw [slot_tile hj hb]
    have := hf i hi j hj
    omega) hl,slot_tile hl hb] at hs
  omega

theorem enclosure {a : Bank} {p : Net} (h : Fits 166 9261 (2^50) a)
    (hp : enclosed a p = true)
    {i j k l : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 21) (hl : l < 21) :
    (p i k:ℝ) ≤ read4 a i j k l + 2^162 := by
  have he : inside (p i) (transpose 166 21 21 1 (level3 a i)) = true := foldAnd_ok hp i hi
  have hf := fits_transpose (s:=21) (t:=1) (fit3 h hi)
  have hs := packed hf he hk (show 21*(21*0+l)+j < 441 by omega)
  rw [transpose_slot hl (show 0 < 1 by decide) hj] at hs
  unfold read4 val
  rw [Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]
  exact Nat.cast_le.mpr (show p i k ≤ slot 166 (level3 a i l) (21*k+j) by simpa using hs)

theorem inside_sum {x : ℝ} (hx : x ∈ Set.Icc 0 1) (a : ℝ) {p q : ℕ → ℝ}
    (h : ∀ i < 21, p i ≤ q i + a) : line (B x) p ≤ line (B x) q + a := by
  unfold line B
  rw [← one_mul a,← mass 20 x,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (basis_nn hx _ _)

theorem on_orthant {a : Bank} {p : Net} {g : ℕ} {t : Tree}
    (h : Fits 166 9261 (2^50) a) (hp : enclosed a p = true)
    (hg : check p (target g) t = true)
    {x y z w : ℝ} (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (ht : w ∈ Set.Icc 0 1) :
    (g:ℝ) ≤ price a x y z w := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale^4 by unfold scale;norm_num)
  rw [price,← eval4_id h]
  have he : (target g:ℝ) = (scale:ℝ)^4*g + (2:ℝ)^162 := by unfold target;norm_num; ring
  apply le_of_add_le_add_right (a:=(2:ℝ)^162)
  rw [← he]
  refine (lower hg hx hz).trans ?_
  unfold value eval4
  apply inside_sum hx
  intro i hi
  rw [line_flip (B y)]
  apply inside_sum hz
  intro k hk
  rw [← sub_le_iff_le_add]
  apply line_cost _ hy;intro j hj
  apply line_cost _ ht;intro l hl
  exact sub_le_iff_le_add.mpr (enclosure h hp hi hj hk hl)
end
end Thomson.PackedShell.Plane
#print axioms Thomson.PackedShell.Plane.on_orthant
