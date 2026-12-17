import ShellPhysicalKLCauchy
import ShellPhysicalKLOdd
import EarlyJetEncode

/-! Reuse the signed code-injectivity lemma from the 19D coefficient
checker. Here the two arrays have 21^4 slots, 166 bits per slot. -/
namespace Thomson.PackedShell.Convolution
open Finset EarlyJet.Packed
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def base : ℤ := 2^width
def raw (x : ℕ) (i : ℕ) : ℤ := slot width x i
def vec (n x : ℕ) (i : Fin n) := raw x i.val

theorem base_pos : 0 < base := by unfold base;positivity

theorem mask_tile (s x : ℕ) : mask s x = tile width (dim*s) x := by
  rw [mask,tile,← pow_mul,show width*9261*(21*s) = width*(dim*s) by unfold dim;ring]

theorem small_bounds {a n x : ℕ} (ha : a < width)
    (h : x &&& tile width n (2^a-1) = x) :
    x < 2^(width*n) ∧ ∀ k < n, slot width x k < 2^a := by
  have he : 2^a-1 < (2:ℕ)^width :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) ha.le)
  constructor
  · exact h.symm.trans_lt ((Nat.and_le_right).trans_lt (tile_bound (by decide) he _))
  intro k hk
  have hh := suffix (m:=width) (k:=0) (b:=a) (by omega) x hk
  rw [Nat.shiftRight_zero,h,pow_zero,Nat.div_one] at hh
  rw [hh]
  exact Nat.mod_lt _ (by positivity)

theorem code_vec (n x : ℕ) : code base (vec n x) = (low width x n:ℤ) := by
  induction n with
  | zero => simp [code,low,Nat.mod_one]
  | succ n ih =>
    rw [code,Fin.sum_univ_castSucc]
    change code base (vec n x) + (slot width x n:ℤ)*base^n = _
    rw [ih,low_step,pow_mul,base]
    push_cast
    ring

theorem code_of_lt {n x : ℕ} (h : x < 2^(width*n)) :
    code base (vec n x) = (x:ℤ) := by
  rw [code_vec,low,Nat.mod_eq_of_lt h]

theorem narrow_spec {x : ℕ} (h : narrow x = true) :
    code base (vec dim x) = (x:ℤ) ∧ ∀ i, 0 ≤ vec dim x i ∧ vec dim x i < 2^small := by
  rw [narrow,beq_iff_eq,mask_tile,Nat.mul_one] at h
  obtain ⟨hs,hb⟩ := small_bounds (by decide : small < width) h
  refine ⟨code_of_lt hs,fun i => ⟨Nat.cast_nonneg _,?_⟩⟩
  unfold vec raw
  exact_mod_cast hb i.val i.isLt

theorem plus_bit {x : ℕ} (h : narrow x = true) (i : Fin dim)
    (hpos : 0 < vec dim x i) :
    (x + mask 1 (2^small-1)).testBit (width*i.val + small) = true := by
  rw [narrow,beq_iff_eq,mask_tile,Nat.mul_one] at h
  have hb := (small_bounds (by decide : small < width) h).2
  have hh (k) (hk : k < dim) :
      slot width x k + slot width (tile width dim (2^small-1)) k < 2^width := by
    rw [slot_tile hk (by decide : 2^small-1 < (2:ℕ)^width)]
    have := hb _ hk
    unfold width small at *
    omega
  have hz : 0 < slot width x i.val := by
    unfold vec raw at hpos
    exact_mod_cast hpos
  have hg := hb _ i.isLt
  rw [mask_tile,Nat.mul_one]
  have he := congrArg (fun a : ℕ => a.testBit small) (slot_add hh i.isLt)
  simp only [slot_bits,decide_eq_true (by decide : small < width),Bool.true_and,
    slot_tile i.isLt (by decide : 2^small-1 < (2:ℕ)^width)] at he
  rw [he]
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    <;> unfold small at * <;> omega

theorem no_overlap {x y : ℕ} (hx : narrow x = true) (hy : narrow y = true)
    (h : disjoint x y = true) (i : Fin dim) (hpos : 0 < vec dim x i) :
    vec dim y i = 0 := by
  have hy' := (narrow_spec hy).2 i
  by_contra hn
  have one := plus_bit hx i hpos
  have two := plus_bit hy i (by omega)
  rw [disjoint,beq_iff_eq,high,mask_tile 1 (2^small),Nat.mul_one] at h
  have he := congrArg (fun v : ℕ => v.testBit (width*i.val + small)) h
  simp only [Nat.testBit_and,one,two,Bool.true_and,
    tile_at i.isLt (by decide : small < width) (by decide : 2^small < (2:ℕ)^width),
    Nat.testBit_two_pow_self,Nat.zero_testBit] at he
  contradiction

theorem comparison {L R : ℕ} (h : compareRaw L R = true)
    (f : Fin (dim+dim) → ℤ)
    (hf : ∀ i, 2 * |f i| < base)
    (he : code base f = (L:ℤ) - R) : ∀ i, 0 ≤ f i := by
  rw [compareRaw,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,mask_tile,
    show dim*2 = dim+dim by omega] at h
  obtain ⟨hl,hm⟩ := small_bounds (by decide : 160 < width) h.2
  have h1 : code base f = code base (vec (dim+dim) (L-R)) := by
    rw [he,code_of_lt hl]
    omega
  have hs (i : Fin (dim+dim)) : 2 * |vec (dim+dim) (L-R) i| < base := by
    have hb := hm i.val i.isLt
    rw [vec,raw,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold base width at *
    omega
  rw [code_injective base_pos _ _ hf hs h1]
  intro i
  unfold vec raw
  exact Nat.cast_nonneg _

end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.comparison
#print axioms Thomson.PackedShell.Convolution.no_overlap

/-! Signed Kronecker product on integer coefficient vectors. No bound
on the result of the convolution is used until the final comparison. -/
namespace Thomson.PackedShell.Convolution
open Finset EarlyJet.Packed
set_option maxHeartbeats 1900000

def plusIndex {n : ℕ} (i j : Fin n) : Fin (n+n) :=
  ⟨i.val+j.val, Nat.add_lt_add i.isLt j.isLt⟩

def conv {α : Type} [Semiring α] {n : ℕ} (f g : Fin n → α) (k : Fin (n+n)) :=
  ∑ i, ∑ j, if plusIndex i j = k then f i*g j else 0

def pad {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (k : Fin (n+n)) :=
  if h : k.val < n then f ⟨_,h⟩ else 0

def atom {α : Type} [One α] [Zero α] (n : ℕ) (k : Fin n) : α :=
  if k.val = 0 then 1 else 0

theorem conv_apply {α : Type} [CommSemiring α] {n : ℕ}
    (f g : Fin n → α) (P : Fin (n+n) → α) :
    ∑ k, conv f g k * P k = ∑ i, ∑ j, f i * g j * P (plusIndex i j) := by
  simp only [conv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul]

theorem code_conv {n : ℕ} (f g : Fin n → ℤ) :
    code base (conv f g) = code base f * code base g := by
  unfold code
  rw [conv_apply,sum_mul]
  simp only [mul_sum,plusIndex,pow_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem code_plus {n : ℕ} (f g : Fin n → ℤ) :
    code base (fun i => f i + g i) = code base f + code base g := by
  simp only [code,add_mul,Finset.sum_add_distrib]

theorem code_minus {n : ℕ} (f g : Fin n → ℤ) :
    code base (fun i => f i - g i) = code base f - code base g := by
  simp only [code,sub_mul,Finset.sum_sub_distrib]

theorem code_scale {n : ℕ} (c : ℤ) (f : Fin n → ℤ) :
    code base (fun i => c * f i) = c * code base f := by
  simp only [code,mul_assoc,Finset.mul_sum]

theorem code_pad {n : ℕ} (f : Fin n → ℤ) :
    code base (pad f) = code base f := by
  rw [code, Fin.sum_univ_add]
  have ha (i : Fin n) : pad f (Fin.castAdd n i) = f i := by simp [pad,i.isLt]
  have hb (i : Fin n) : pad f (Fin.natAdd n i) = 0 := by simp [pad]
  simp only [ha,hb,zero_mul,sum_const_zero,add_zero]
  rfl

theorem code_atom {n : ℕ} (hn : 0 < n) :
    code base (atom n) = 1 := by
  let k : Fin n := ⟨0,hn⟩
  have h (i : Fin n) : i.val = 0 ↔ i = k := by rw [Fin.ext_iff]
  simp [code,atom,h,k,ite_mul]

def sized (f : Fin dim → ℤ) :=
  ∀ i, 0 ≤ f i ∧ f i < 2^small

theorem pad_le {f : Fin dim → ℤ} (h : sized f) (i : Fin (dim+dim)) :
    0 ≤ pad f i ∧ pad f i < 2^small := by
  rw [pad]
  split
  · exact h _
  · norm_num [small]

theorem conv_le {f g : Fin dim → ℤ} (hf : sized f) (hg : sized g)
    (k : Fin (dim+dim)) : 0 ≤ conv f g k ∧ conv f g k ≤ 2^136 := by
  constructor
  · apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hf i).1 (hg j).1
    · exact le_rfl
  · refine le_trans (b := ∑ _i : Fin dim, ∑ _j : Fin dim, ((2:ℤ)^small * 2^small)) ?_ ?_
    · apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      split
      · exact mul_le_mul (hf i).2.le (hg j).2.le (hg j).1 (by positivity)
      · positivity
    · rw [sum_const,card_univ,Fintype.card_fin,sum_const,card_univ,Fintype.card_fin]
      norm_num [dim,small,smul_eq_mul]

end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.code_conv
#print axioms Thomson.PackedShell.Convolution.conv_le

/-! Concatenation preserves exactly all 21^4 signed words. -/
namespace Thomson.PackedShell.Convolution
open Finset EarlyJet.Packed
set_option maxHeartbeats 2000000

def FitsBank (p : Bank) := ∀ i < 21, fitsCheck p i = true

theorem short_row {p : Bank} (h : FitsBank p) (i : ℕ) (hi : i < 21) :
    p i < 2^(width*9261) := by
  have h0 : p i &&& tile width 9261 (2^51-1) = p i := eq_of_beq (h i hi)
  exact (small_bounds (by decide : 51 < width) h0).1

theorem joinFrom_size {p : Bank} (h : FitsBank p) (s k : ℕ) (hk : s+k ≤ 21) :
    joinFrom p s k < 2^(width*9261*k) := by
  induction k generalizing s with
  | zero => simp [joinFrom]
  | succ k ih =>
    rw [joinFrom,Nat.shiftLeft_eq, Nat.mul_succ (width*9261) k,pow_add]
    rw [Nat.add_comm (p s)]
    refine lt_of_lt_of_le (b:=(joinFrom p (s+1) k + 1)*2^(width*9261)) ?_ ?_
    · rw [Nat.succ_mul (joinFrom p (s+1) k)]
      exact Nat.add_lt_add_left (short_row h s (by omega)) _
    · exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (ih (s+1) (by omega)))

theorem join_size {p : Bank} (h : FitsBank p) :
    join p < 2^(width*dim) := joinFrom_size h 0 21 le_rfl

theorem joinFrom_bit {p : Bank} (h : FitsBank p) (i k s b : ℕ)
    (hi : i < k) (hk : s+k ≤ 21) (hb : b < width*9261) :
    (joinFrom p s k).testBit (width*9261*i+b) = (p (s+i)).testBit b := by
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    rw [joinFrom,Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm,
      Nat.testBit_two_pow_mul_add _ (short_row h s (by omega))]
    cases i with
    | zero => simp [hb]
    | succ i =>
      rw [Nat.mul_succ,if_neg (by omega), show width*9261*i+width*9261+b-width*9261 =
          width*9261*i+b by omega, ih i (s+1) (by omega) (by omega),show s+1+i=s+i.succ by omega]

theorem join_slot {p : Bank} (h : FitsBank p) (i u : ℕ) (hi : i < 21) (hu : u < 9261) :
    raw (join p) (9261*i+u) = raw (p i) u := by
  unfold raw
  apply congrArg Nat.cast
  apply Nat.eq_of_testBit_eq
  intro b
  rw [slot_bits,slot_bits]
  by_cases hb : b < width
  · have hh : width*u + b < width*9261 := by unfold width at *;omega
    rw [show width*(9261*i+u)+b = width*9261*i+(width*u+b) by ring,join,
      joinFrom_bit h i 21 0 _ hi le_rfl hh,zero_add]
  · simp [hb]

theorem word_bound {p : Bank} (h : FitsBank p) (i : Fin dim) :
    0 ≤ vec dim (join p) i ∧ vec dim (join p) i < 2^51 := by
  have hi := i.isLt
  unfold dim at hi
  have hj : i.val/9261 < 21 := by omega
  have hu : i.val%9261 < 9261 := by omega
  unfold vec
  rw [← Nat.div_add_mod i.val 9261,join_slot h _ _ hj hu]
  constructor
  · exact Nat.cast_nonneg _
  · have hp : p (i.val/9261) &&& tile width 9261 (2^51-1) = p (i.val/9261) :=
      eq_of_beq (h _ hj)
    unfold raw
    exact_mod_cast (small_bounds (by decide : 51 < width) hp).2 _ hu

theorem tile_code :
    code base (fun _ : Fin dim => (2:ℤ)^50) = (mask 1 (2^50) : ℤ) := by
  rw [mask_tile,mul_one,← code_of_lt (tile_bound (by decide : 0 < width)
    (by decide : 2^50 < (2:ℕ)^width) dim)]
  congr 1
  funext i
  rw [vec,raw,slot_tile i.isLt (by decide : 2^50 < (2:ℕ)^width)]
  norm_num

end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.join_slot

namespace Thomson.PackedShell.Convolution
open Finset EarlyJet.Packed
set_option maxHeartbeats 2300000

abbrev V := Fin dim → ℤ
abbrev W := Fin (dim+dim) → ℤ

def lp (x : Ends) : V := vec dim x.lp
def ln (x : Ends) : V := vec dim x.ln
def hp (x : Ends) : V := vec dim x.hp
def hn (x : Ends) : V := vec dim x.hn

structure Certified (x : Ends) : Prop where
  lp_code : code base (lp x) = x.lp
  ln_code : code base (ln x) = x.ln
  hp_code : code base (hp x) = x.hp
  hn_code : code base (hn x) = x.hn
  lp_size : sized (lp x)
  ln_size : sized (ln x)
  hp_size : sized (hp x)
  hn_size : sized (hn x)
  lp_disj : ∀ i, 0 < lp x i → hn x i = 0
  ln_disj : ∀ i, 0 < ln x i → hp x i = 0

theorem certified {x : Ends} (h : valid x = true) : Certified x := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨(narrow_spec a).1,(narrow_spec b).1,(narrow_spec c).1,(narrow_spec d).1,
    (narrow_spec a).2,(narrow_spec b).2,(narrow_spec c).2,(narrow_spec d).2,
    no_overlap a d e,no_overlap b c f⟩

theorem comm {n : ℕ} (f g : Fin n → ℤ) (k : Fin (n+n)) :
    conv f g k = conv g f k := by
  unfold conv
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm,show plusIndex j i = plusIndex i j by ext;exact add_comm _ _]

def lower (x y : Ends) (k : Fin (dim+dim)) :=
  conv (lp x) (lp y) k + conv (ln x) (ln y) k -
  (conv (hp x) (hn y) k + conv (hn x) (hp y) k)
def upper (x y : Ends) (k : Fin (dim+dim)) :=
  conv (hp x) (hp y) k + conv (hn x) (hn y) k -
  (conv (lp x) (ln y) k + conv (ln x) (lp y) k)

theorem lower_size {x y : Ends} (ha : Certified x) (hb : Certified y) (k : Fin (dim+dim)) :
    -(2^137) ≤ lower x y k ∧ lower x y k ≤ 2^137 := by
  have a := conv_le ha.lp_size hb.lp_size k
  have b := conv_le ha.ln_size hb.ln_size k
  have c := conv_le ha.hp_size hb.hn_size k
  have d := conv_le ha.hn_size hb.hp_size k
  unfold lower
  omega

theorem upper_size {x y : Ends} (ha : Certified x) (hb : Certified y) (k : Fin (dim+dim)) :
    -(2^137) ≤ upper x y k ∧ upper x y k ≤ 2^137 := by
  have a := conv_le ha.hp_size hb.hp_size k
  have b := conv_le ha.hn_size hb.hn_size k
  have c := conv_le ha.lp_size hb.ln_size k
  have d := conv_le ha.ln_size hb.lp_size k
  unfold upper
  omega

theorem lower_code {x y : Ends} (ha : Certified x) (hb : Certified y) :
    code base (lower x y) = (x.lp:ℤ)*y.lp + (x.ln:ℤ)*y.ln -
        ((x.hp:ℤ)*y.hn+(x.hn:ℤ)*y.hp) := by
  unfold lower
  rw [code_minus,code_plus,code_plus,code_conv,code_conv,code_conv,code_conv,
    ha.lp_code,ha.ln_code,ha.hp_code,ha.hn_code,hb.lp_code,hb.ln_code,hb.hp_code,hb.hn_code]

theorem upper_code {x y : Ends} (ha : Certified x) (hb : Certified y) :
    code base (upper x y) = (x.hp:ℤ)*y.hp + (x.hn:ℤ)*y.hn -
        ((x.lp:ℤ)*y.ln+(x.ln:ℤ)*y.lp) := by
  unfold upper
  rw [code_minus,code_plus,code_plus,code_conv,code_conv,code_conv,code_conv,
    ha.lp_code,ha.ln_code,ha.hp_code,ha.hn_code,hb.lp_code,hb.ln_code,hb.hp_code,hb.hn_code]

end Thomson.PackedShell.Convolution

namespace Thomson.PackedShell.Convolution
open Finset EarlyJet.Packed
set_option maxHeartbeats 2500000

def intervalLo (x : Ends) (i : Fin dim) := lp x i - hn x i
def intervalHi (x : Ends) (i : Fin dim) := hp x i - ln x i

theorem pad_in {f : V} (i : Fin dim) : pad f (Fin.castAdd dim i) = f i := by
  simp [pad,i.isLt]

theorem square_low {x y : Ends} (ha : Certified x) (hb : Certified y)
    (h : squareLo x y = true) (i : Fin dim) :
    (grid:ℤ) * intervalLo y i ≤ lower x x (Fin.castAdd dim i) := by
  let f : W := fun k => lower x x k - (grid:ℤ)*(pad (lp y) k - pad (hn y) k)
  have sz (k) : 2 * |f k| < base := by
    have a := lower_size ha ha k
    have b := pad_le hb.lp_size k
    have c := pad_le hb.hn_size k
    unfold small at b c
    unfold f grid base width
    rw [abs_eq_max_neg]
    push_cast
    omega
  unfold squareLo at h
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_scale,code_minus,code_pad,code_pad,lower_code ha ha,hb.lp_code,hb.hn_code]
    push_cast
    ring) (Fin.castAdd dim i)
  rw [intervalLo]
  dsimp only [f] at e
  rw [pad_in,pad_in] at e
  exact sub_nonneg.mp e

theorem square_high {x y : Ends} (ha : Certified x) (hb : Certified y)
    (h : squareHi x y = true) (i : Fin dim) :
    upper x x (Fin.castAdd dim i) ≤ (grid:ℤ) * intervalHi y i := by
  let f : W := fun k => (grid:ℤ)*(pad (hp y) k - pad (ln y) k) - upper x x k
  have sz (k) : 2 * |f k| < base := by
    have a := upper_size ha ha k
    have b := pad_le hb.hp_size k
    have c := pad_le hb.ln_size k
    unfold small at b c
    unfold f grid base width
    rw [abs_eq_max_neg]
    push_cast
    omega
  unfold squareHi at h
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_scale,code_minus,code_pad,code_pad,upper_code ha ha,hb.hp_code,hb.ln_code]
    push_cast
    ring) (Fin.castAdd dim i)
  rw [intervalHi]
  dsimp only [f] at e
  rw [pad_in,pad_in] at e
  exact sub_nonneg.mp e

def bias : V := fun _ => 2^50
def coeff (p : Bank) (i : Fin dim) := vec dim (join p) i - bias i

theorem bias_size (p : Bank) (ha : FitsBank p) (i : Fin (dim+dim)) :
    -(2^50) ≤ pad (coeff p) i ∧ pad (coeff p) i ≤ 2^50 := by
  rw [pad]
  split
  · rename_i hk
    have hh := word_bound ha ⟨_,hk⟩
    unfold coeff bias
    omega
  · norm_num

theorem coeff_code (p : Bank) (h : FitsBank p) :
    code base (coeff p) = (join p:ℤ) - mask 1 (2^50) := by
  unfold coeff bias
  rw [code_minus,code_of_lt (join_size h),tile_code]

theorem atom_size (i : Fin (dim+dim)) : 0 ≤ (atom _ i:ℤ) ∧ (atom _ i:ℤ) ≤ 1 := by
  unfold atom
  split <;> norm_num

theorem atom_in (i : Fin dim) : (atom _ (Fin.castAdd dim i):ℤ) = atom _ i := rfl

theorem price_low {x y : Ends} {p : Bank} (ha : Certified x) (hb : Certified y)
    (hc : FitsBank p) (h : lowPrice x y p = true) (i : Fin dim) :
    (grid:ℤ)*coeff p i ≤ (grid:ℤ)*grid*atom dim i + 2*lower x y (Fin.castAdd dim i) := by
  let f : W := fun k => (grid:ℤ)*grid*atom _ k + 2*lower x y k - (grid:ℤ)*pad (coeff p) k
  have sz (k) : 2 * |f k| < base := by
    have a := lower_size ha hb k
    have b := bias_size p hc k
    have c := atom_size k
    unfold f grid base width
    rw [abs_eq_max_neg]
    push_cast
    omega
  unfold lowPrice at h
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_plus,code_scale,code_scale,code_scale,code_pad,coeff_code p hc,
      lower_code ha hb,code_atom (by decide : 0 < dim+dim)]
    push_cast
    ring) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [atom_in,pad_in] at e
  exact sub_nonneg.mp e

theorem price_high {x y : Ends} {p : Bank} (ha : Certified x) (hb : Certified y)
    (hc : FitsBank p) (h : highPrice x y p = true) (i : Fin dim) :
    (grid:ℤ)*grid*atom dim i + 2*upper x y (Fin.castAdd dim i) ≤ -(grid:ℤ)*coeff p i := by
  let f : W := fun k => -(grid:ℤ)*pad (coeff p) k - ((grid:ℤ)*grid*atom _ k + 2*upper x y k)
  have sz (k) : 2 * |f k| < base := by
    have a := upper_size ha hb k
    have b := bias_size p hc k
    have c := atom_size k
    unfold f grid base width
    rw [abs_eq_max_neg]
    push_cast
    omega
  unfold highPrice at h
  have e := comparison h f sz (by
    dsimp only [f]
    rw [code_minus,code_plus,code_scale,code_scale,code_scale,code_pad,coeff_code p hc,
      upper_code ha hb,code_atom (by decide : 0 < dim+dim)]
    push_cast
    ring) (Fin.castAdd dim i)
  dsimp only [f] at e
  rw [atom_in,pad_in] at e
  exact sub_nonneg.mp e

end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.price_low
#print axioms Thomson.PackedShell.Convolution.price_high

namespace Thomson.PackedShell.Convolution
open Finset
noncomputable section
set_option maxHeartbeats 2000000

abbrev R := Fin dim → ℝ

def Inside (x : Ends) (f : R) := ∀ i, (intervalLo x i:ℝ) ≤ f i ∧ f i ≤ intervalHi x i

structure Split (x : Ends) (i : Fin dim) (t : ℝ) : Prop where
  pos0 : 0 ≤ (lp x i:ℝ)
  neg0 : 0 ≤ (ln x i:ℝ)
  pos1 : (lp x i:ℝ) ≤ max t 0
  neg1 : (ln x i:ℝ) ≤ max (-t) 0
  pos2 : max t 0 ≤ (hp x i:ℝ)
  neg2 : max (-t) 0 ≤ (hn x i:ℝ)

theorem split {x : Ends} {f : R} (hx : Certified x) (h : Inside x f)
    (i : Fin dim) : Split x i (f i) := by
  obtain ⟨a,b⟩ := h i
  rw [intervalLo, Int.cast_sub] at a
  rw [intervalHi, Int.cast_sub] at b
  have ha : 0 ≤ (lp x i:ℝ) := by exact_mod_cast (hx.lp_size i).1
  have hb : 0 ≤ (ln x i:ℝ) := by exact_mod_cast (hx.ln_size i).1
  have hc : 0 ≤ (hp x i:ℝ) := by exact_mod_cast (hx.hp_size i).1
  have hd : 0 ≤ (hn x i:ℝ) := by exact_mod_cast (hx.hn_size i).1
  refine ⟨ha,hb,?_,?_,max_le (by linarith) hc,max_le (by linarith) hd⟩
  · rcases (hx.lp_size i).1.eq_or_lt with hh|hh
    · rw [← hh,Int.cast_zero]; exact le_max_right _ _
    rw [hx.lp_disj i hh,Int.cast_zero,sub_zero] at a
    exact a.trans (le_max_left _ _)
  · rcases (hx.ln_size i).1.eq_or_lt with hh|hh
    · rw [← hh,Int.cast_zero]; exact le_max_right _ _
    rw [hx.ln_disj i hh,Int.cast_zero,zero_sub] at b
    exact le_trans (by linarith) (le_max_left _ _)

theorem prod_eq (r s : ℝ) :
    r*s = max r 0 * max s 0 + max (-r) 0 * max (-s) 0 -
       (max r 0 * max (-s) 0 + max (-r) 0 * max s 0) := by
  have h (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  calc
    _ = (max r 0 - max (-r) 0) * (max s 0 - max (-s) 0) := by rw [h,h]
    _ = _ := by ring

theorem prod_bound {x y : Ends} {i j : Fin dim} {r s : ℝ}
    (a : Split x i r) (b : Split y j s) :
    (lp x i:ℝ)*lp y j + (ln x i:ℝ)*ln y j -
      ((hp x i:ℝ)*hn y j + (hn x i:ℝ)*hp y j) ≤ r*s ∧
    r*s ≤ (hp x i:ℝ)*hp y j + (hn x i:ℝ)*hn y j -
      ((lp x i:ℝ)*ln y j + (ln x i:ℝ)*lp y j) := by
  have mp (u v z w : ℝ) (h : u ≤ v) (k : z ≤ w) (hu : 0 ≤ u) (hz : 0 ≤ z) :
      u*z ≤ v*w := mul_le_mul h k hz (hu.trans h)
  have pa := a.pos0.trans a.pos1
  have pb := b.pos0.trans b.pos1
  have na := a.neg0.trans a.neg1
  have nb := b.neg0.trans b.neg1
  rw [prod_eq r s]
  exact ⟨sub_le_sub (add_le_add (mp _ _ _ _ a.pos1 b.pos1 a.pos0 b.pos0)
    (mp _ _ _ _ a.neg1 b.neg1 a.neg0 b.neg0))
    (add_le_add (mp _ _ _ _ a.pos2 b.neg2 pa nb) (mp _ _ _ _ a.neg2 b.pos2 na pb)),
    sub_le_sub (add_le_add (mp _ _ _ _ a.pos2 b.pos2 pa pb) (mp _ _ _ _ a.neg2 b.neg2 na nb))
    (add_le_add (mp _ _ _ _ a.pos1 b.neg1 a.pos0 b.neg0)
    (mp _ _ _ _ a.neg1 b.pos1 a.neg0 b.pos0))⟩

theorem conv_bound {x y : Ends} {f g : R}
    (a : Certified x) (b : Certified y) (c : Inside x f) (d : Inside y g)
    (k : Fin (dim+dim)) :
    (lower x y k:ℝ) ≤ conv f g k ∧ conv f g k ≤ (upper x y k:ℝ) := by
  unfold lower upper conv
  simp only [Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · exact (prod_bound (split a c i) (split b d j)).1
    · norm_num
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · exact (prod_bound (split a c i) (split b d j)).2
    · norm_num

end
end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.conv_bound

namespace Thomson.PackedShell.Convolution
noncomputable section
set_option maxHeartbeats 2000000

def cut (f g : R) (i : Fin dim) : ℝ := conv f g (Fin.castAdd dim i)
def sq (f : R) (i : Fin dim) := cut f f i / grid
def pricePoly (f g : R) (i : Fin dim) :=
  (grid:ℝ)*atom _ i + 2*cut (sq f) g i / grid

theorem g_pos : 0 < (grid:ℝ) := by norm_num [grid]

theorem sq_inside {x y : Ends} {f : R}
    (a : Certified x) (b : Certified y)
    (ha : squareLo x y = true) (hb : squareHi x y = true)
    (c : Inside x f) : Inside y (sq f) := by
  intro i
  have e := conv_bound a a c c (Fin.castAdd dim i)
  rw [sq,cut,le_div_iff₀' g_pos,div_le_iff₀' g_pos]
  constructor
  · exact le_trans (by exact_mod_cast square_low a b ha i) e.1
  · exact le_trans e.2 (by exact_mod_cast square_high a b hb i)

theorem atom_cast (i : Fin dim) : (atom _ i:ℝ) = ((atom _ i:ℤ):ℝ) := by
  simp [atom]

theorem price_inside {x y z : Ends} {p q : Bank} {f g : R}
    (a : Certified x) (b : Certified y) (c : Certified z)
    (hp : FitsBank p) (hq : FitsBank q)
    (hxa : squareLo x y = true) (hxb : squareHi x y = true)
    (hya : lowPrice y z p = true) (hyb : highPrice y z q = true)
    (hf : Inside x f) (hg : Inside z g) (i : Fin dim) :
    (coeff p i:ℝ) ≤ pricePoly f g i ∧ pricePoly f g i ≤ -(coeff q i:ℝ) := by
  have sqf := sq_inside a b hxa hxb hf
  have e := conv_bound b c sqf hg (Fin.castAdd dim i)
  have l := Int.cast_le (R:=ℝ) |>.mpr (price_low b c hp hya i)
  have h := Int.cast_le (R:=ℝ) |>.mpr (price_high b c hq hyb i)
  push_cast at l h
  rw [pricePoly,cut,atom_cast,add_div' _ _ _ g_pos.ne',le_div_iff₀' g_pos,div_le_iff₀' g_pos]
  constructor <;> linarith only [e.1,e.2,l,h]

end
end Thomson.PackedShell.Convolution
#print axioms Thomson.PackedShell.Convolution.price_inside
