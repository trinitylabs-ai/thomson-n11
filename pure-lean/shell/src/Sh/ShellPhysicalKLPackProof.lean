import ShellPhysicalKLBank
import Mathlib

/-! Arbitrary packed-width blocks. A transposition exchanges exactly
one tensor index with one bank index and never evaluates a floating
operation. Bounds on the unused bits of a bank word are not required. -/
namespace Thomson.PackedShell
set_option maxHeartbeats 1600000

theorem tile_succ {m : ℕ} (hm : 0 < m) (n x : ℕ) :
    tile m (n+1) x = 2^m * tile m n x + x := by
  have hp : 2 ≤ (2:ℕ)^m := le_self_pow₀ (by norm_num) (by omega)
  simp only [tile,pow_mul,← Nat.geomSum_eq hp,geom_sum_succ]
  ring

theorem tile_bits {m n x i : ℕ} (hm : 0 < m) (hx : x < 2^m) :
    (tile m n x).testBit i = true ↔
      ∃ k < n, ∃ r < m, i = m*k+r ∧ x.testBit r = true := by
  induction n generalizing i with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile_succ hm,Nat.testBit_two_pow_mul_add _ hx]
    constructor
    · split
      · intro h
        exact ⟨0,by omega,i,by omega,by simp,h⟩
      · intro h
        obtain ⟨k,hk,r,hr,he,ht⟩ := ih.mp h
        exact ⟨k+1,by omega,r,hr,by rw [Nat.mul_succ];omega,ht⟩
    · rintro ⟨k,hk,r,hr,rfl,ht⟩
      cases k with
      | zero => simpa [hr] using ht
      | succ k =>
        rw [Nat.mul_succ,if_neg (by omega)]
        exact ih.mpr ⟨k,by omega,r,hr,by omega,ht⟩

theorem same_block {m i j r z : ℕ} (hr : r < m) (hz : z < m)
    (he : m*i+r = m*j+z) : i=j ∧ r=z := by
  rcases lt_trichotomy i j with hl|eq|hg
  · have h := Nat.mul_le_mul_left m (show i+1 ≤ j from hl)
    rw [Nat.mul_succ] at h
    omega
  · subst j;omega
  · have h := Nat.mul_le_mul_left m (show j+1 ≤ i from hg)
    rw [Nat.mul_succ] at h
    omega

theorem tile_at {m n x k r : ℕ} (hk : k < n) (hr : r < m) (hx : x < 2^m) :
    (tile m n x).testBit (m*k+r) = x.testBit r := by
  apply Bool.eq_iff_iff.mpr
  rw [tile_bits (by omega) hx]
  constructor
  · rintro ⟨j,hj,z,hz,he,ht⟩
    exact (same_block hr hz he).2.symm ▸ ht
  · exact fun h => ⟨k,hk,r,hr,rfl,h⟩

theorem foldOr_bits {f : ℕ → ℕ} {n i : ℕ} :
    (foldOr f n).testBit i = true ↔ ∃ k < n, (f k).testBit i = true := by
  induction n with
  | zero => simp [foldOr]
  | succ n ih =>
    rw [foldOr,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,hk,h⟩|h)
      · exact ⟨k,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      rcases (show k ≤ n by omega).eq_or_lt with rfl|lt
      · exact Or.inr h
      · exact Or.inl ⟨k,lt,h⟩

theorem slot_bits (m x k i : ℕ) :
    (slot m x k).testBit i = (decide (i < m) && x.testBit (m*k+i)) := by
  simp only [slot,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem mask_bits {m n s t a : ℕ} (hms : 0 < m*s) (hn : 0 < n) :
    (columnMask m n s t).testBit a = true ↔ ∃ k < t, ∃ r < m*s, a=m*s*(n*k)+r := by
  have ht := Nat.mul_le_mul_left (m*s) (show 1 ≤ n from hn)
  rw [Nat.mul_one] at ht
  have hx : 2^(m*s)-1 < (2:ℕ)^(m*s*n) :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num)) (Nat.pow_le_pow_right (by norm_num) ht)
  rw [columnMask,mul_right_comm m n s,tile_bits (by omega) hx]
  simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Nat.mul_assoc]
  simp only [Nat.mul_assoc] at ht
  constructor
  · rintro ⟨k,hk,r,_,he,hr⟩
    exact ⟨k,hk,r,hr,he⟩
  · rintro ⟨k,hk,r,hr,he⟩
    exact ⟨k,hk,r,hr.trans_le ht,he,hr⟩

theorem transposeBit {m n s t d k z : ℕ} (hd : d < n) (hk : k < t)
    (hz : z < m*s) (a : Bank) (i : ℕ) :
    (transpose m n s t a i).testBit (m*s*(n*k+d)+z) =
      (a d).testBit (m*s*(n*k+i)+z) := by
  apply Bool.eq_iff_iff.mpr
  unfold transpose
  rw [foldOr_bits]
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq,mask_bits (by omega : 0 < m*s) (by omega : 0 < n)]
  constructor
  · rintro ⟨j,hj,hge,ha,b,hb,r,hr,he⟩
    have hid : m*s*(n*k+d)+z = m*s*(n*b+j)+r := by
      rw [Nat.mul_add (m*s) (n*b) j];omega
    obtain ⟨heq,er⟩ := same_block hz hr hid
    obtain ⟨h1,h2⟩ := same_block hd hj heq
    subst b j r
    rw [show m*s*i + (m*s*(n*k+d)+z-m*s*d) = m*s*(n*k+i)+z by
      rw [Nat.mul_add (m*s) (n*k) d,Nat.mul_add (m*s) (n*k) i];omega] at ha
    exact ha
  · intro h
    refine ⟨d,hd,?_,?_,k,hk,z,hz,?_⟩
    · rw [Nat.mul_add (m*s) (n*k) d];omega
    · rw [show m*s*i + (m*s*(n*k+d)+z-m*s*d) = m*s*(n*k+i)+z by
        rw [Nat.mul_add (m*s) (n*k) d,Nat.mul_add (m*s) (n*k) i];omega]
      exact h
    · rw [Nat.mul_add (m*s) (n*k) d];omega

theorem transpose_slot {m n s t d k r : ℕ} (hd : d < n) (hk : k < t)
    (hr : r < s) (a : Bank) (i : ℕ) :
    slot m (transpose m n s t a i) (s*(n*k+d)+r) =
      slot m (a d) (s*(n*k+i)+r) := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [slot_bits,slot_bits]
  by_cases hl : l < m
  · have h := Nat.mul_le_mul_left m (show r+1 ≤ s from hr)
    rw [Nat.mul_succ] at h
    rw [Nat.mul_add m, Nat.mul_add m (s*(n*k+i)) r,← mul_assoc m s,← mul_assoc m s,
      Nat.add_assoc,Nat.add_assoc,transposeBit hd hk (by omega)]
  · simp [hl]

end Thomson.PackedShell
#print axioms Thomson.PackedShell.transpose_slot
