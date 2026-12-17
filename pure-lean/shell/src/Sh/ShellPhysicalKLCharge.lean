import ShellPhysicalKLWeights
namespace Thomson.PackedShell
open Finset
set_option maxHeartbeats 2000000

def Fits (m n b : ℕ) (x : Bank) := ∀ i < 21, ∀ l < n, slot m (x i) l < 2*b
noncomputable def val (m b : ℕ) (x : Bank) (i l : ℕ) : ℝ := (slot m (x i) l : ℝ) - b

theorem power_slot {m n b : ℕ} {x : Bank} (hb : 0 < b)
    (hm : gain*(2*b) ≤ 2^m) (hx : Fits m n b x)
    {i l : ℕ} (hi : i < 21) (hl : l < n) :
    slot m (power m n b U x i) l =
      (∑ j ∈ range (i+1), matrix U i j * slot m (x j) l) + matrix U i 21 * b := by
  have hb' : b < 2^m := lt_of_lt_of_le (by unfold gain;omega) hm
  rw [power,foldPlus_eq]
  exact weighted hb' _ (total_sum hi) hi hm (fun j hj => hx j (by omega)) (by omega) hl

theorem fits_power {m n b : ℕ} {x : Bank} (hb : 0 < b)
    (hm : gain*(2*b) ≤ 2^m) (hx : Fits m n b x) :
    Fits m n (b*gain) (power m n b U x) := by
  intro i hi l hl
  rw [power_slot hb hm hx hi hl]
  have h1 : (∑ j ∈ range (i+1), matrix U i j * slot m (x j) l) ≤
      ∑ j ∈ range (i+1), matrix U i j * (2*b-1) := by
    refine sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Nat.le_pred_of_lt ?_)
    exact hx _ ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hi) _ hl
  have h2 := Nat.mul_le_mul_left (matrix U i 21) (show b ≤ 2*b-1 by omega)
  refine (Nat.add_le_add h1 h2).trans_lt ?_
  rw [← sum_mul,← add_mul,total_sum hi]
  unfold gain;omega

theorem val_power {m n b : ℕ} {x : Bank} (hb : 0 < b)
    (hm : gain*(2*b) ≤ 2^m) (hx : Fits m n b x)
    {i l : ℕ} (hi : i < 21) (hl : l < n) :
    val m (b*gain) (power m n b U x) i l =
      ∑ j ∈ range (i+1), (matrix U i j:ℝ) * val m b x j l := by
  unfold val
  rw [power_slot hb hm hx hi hl,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,
    ← total_sum hi,Nat.cast_add,Nat.cast_sum]
  simp only [Nat.cast_mul,mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem fits_transpose {m b s t : ℕ} {x : Bank} (hx : Fits m (s*(21*t)) b x) :
    Fits m (s*(21*t)) b (transpose m 21 s t x) := by
  intro i hi l hl
  have hs : 0 < s := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  have hnum : l / s < 21*t := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm];exact hl)
  have hk : l/s/21 < t :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 21)).mpr (by rw [mul_comm];exact hnum)
  have hd := Nat.mod_lt (l/s) (by decide : 0 < 21)
  have hr := Nat.mod_lt l hs
  have he : s*(21*(l/s/21)+l/s%21)+l%s = l := by rw [Nat.div_add_mod,Nat.div_add_mod]
  rw [← he,transpose_slot hd hk hr]
  apply hx _ hd
  have hi' : 21*(l/s/21)+i < 21*t := by omega
  have hu := Nat.mul_le_mul_left s (show 21*(l/s/21)+i+1 ≤ 21*t from hi')
  rw [Nat.mul_succ] at hu
  omega

theorem slot_add {m n : ℕ} {x y : ℕ} (h : ∀ l < n, slot m x l + slot m y l < 2^m)
    {l : ℕ} (hl : l < n) :
    slot m (x+y) l = slot m x l + slot m y l := by
  have hs := slot_sum (m:=m) (n:=n) (s:={0,1}) (fun i => if i=0 then x else y)
    (fun _ => 1) (by simpa using h) hl
  simpa using hs

theorem under_le {m n b k q : ℕ} {a : Bank} (hk : k < m) (hq : q ≤ 2^k)
    (hb : 2*b ≤ 2^k) (ha : Fits m n b a) (h : under m n k 21 q a = true)
    {i l : ℕ} (hi : i < 21) (hl : l < n) :
    q ≤ slot m (a i) l := by
  have hs := bit_price hk h hi hl
  have hp : 2^k*2 ≤ (2:ℕ)^m := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hk
  have hq' : 2^k-q < (2:ℕ)^m := by
    have : 0 < (2:ℕ)^k := by positivity
    omega
  rw [slot_add (n:=n) (fun l hl => by
        rw [slot_tile hl hq']
        have := ha i hi l hl
        omega) hl,slot_tile hl hq'] at hs
  omega

end Thomson.PackedShell
#print axioms Thomson.PackedShell.val_power
#print axioms Thomson.PackedShell.fits_transpose
#print axioms Thomson.PackedShell.under_le
