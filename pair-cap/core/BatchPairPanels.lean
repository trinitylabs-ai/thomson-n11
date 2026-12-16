import PairModelPanels
import EarlyJetEncode
import Mathlib.Data.Nat.Bitwise
import BatchPairTests
import PairModelPanelF0B2

-- Begin PairModelPanelBits.lean

/-! Reuse the same radix injectivity proof as the physical shell jet. Here
the factor entries come from packed columns, with one bulk mask check for
every digit bound.  The target matrix receives the same treatment. -/
namespace Thomson.Radix.Panel
open Thomson.EarlyJet.Packed Finset
set_option maxHeartbeats 1200000

theorem tile_step (w n : Nat) : tile w (n+1) = 1 + 2^w*tile w n := by
  rw [tile,Nat.shiftLeft_eq,Nat.mul_comm]

theorem fits_step {w b n x : Nat} (hb : b < w) (h : fits w b (n+1) x = true) :
    x % 2^w < 2^(b+1) ∧ fits w b n (x/2^w) = true := by
  have ht : 2^(b+1)-1 < (2:ℕ)^w := by
    have hp : 0 < (2:ℕ)^(b+1) := by positivity
    have hle : (2:ℕ)^(b+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
    omega
  rw [fits,beq_iff_eq,tile_step,
      show (2^(b+1)-1)*(1+2^w * tile w n) = 2^(b+1)-1+2^w*((2^(b+1)-1)*tile w n) by ring] at h
  constructor
  · have e := congrArg (fun y : ℕ => y % 2^w) h
    simp only [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht] at e
    have hp : 0 < (2:ℕ)^(b+1) := by positivity
    have hle : x % 2^w ≤ 2^(b+1)-1 := by rw [← e]; exact Nat.and_le_right
    omega
  · have e := congrArg (fun y : ℕ => y / 2^w) h
    simp only [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (by positivity : 0 < 2^w),
      Nat.div_eq_of_lt ht,zero_add] at e
    exact beq_iff_eq.mpr e

theorem read_succ (w b x i : Nat) :
    read w b x (i+1) = read w b (x/2^w) i := by
  simp only [read,digit,Nat.shiftRight_eq_div_pow,mul_add,mul_one,pow_add,Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2^(w*i))]

theorem read_bound {w b n x : Nat} (hb : b < w) (h : fits w b n x = true)
    {i : ℕ} (hi : i < n) : |read w b x i| ≤ (2:ℤ)^b := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have ⟨hl,hr⟩ := fits_step hb h
    cases i with
    | zero =>
      rw [pow_succ] at hl
      simp only [read,digit,mul_zero,Nat.shiftRight_zero,abs_le]
      have hq : ((2^b:ℕ):ℤ) = (2:ℤ)^b := by push_cast; rfl
      rw [← hq]
      omega
    | succ i =>
      rw [read_succ]
      exact ih hr (by omega)

theorem centered_step (w b n x : ℕ) :
    centered w b (n+1) x =
    read w b x 0 + centered w b n (x/2^w) * ((2^w:ℕ):ℤ) := by
  have he := congrArg (fun k : ℕ => (k:ℤ)) (Nat.mod_add_div x (2^w))
  simp only [centered,read,tile_step,digit,mul_zero,Nat.shiftRight_zero]
  push_cast at he ⊢
  linear_combination -he

theorem centered_eq {w b n x : Nat} (hb : b < w) (h : fits w b n x = true) :
    centered w b n x = Thomson.EarlyJet.Packed.code ((2^w:ℕ):ℤ) (fun i : Fin n => read w b x i.val) := by
  induction n generalizing x with
  | zero =>
    simp [fits,tile] at h
    subst x; simp [centered,tile,Thomson.EarlyJet.Packed.code]
  | succ n ih =>
    rw [centered_step,ih (fits_step hb h).2,split_code]
    simp only [Fin.val_zero,Fin.val_succ,read_succ]

theorem horner_eq (r : ℕ) (f : ℕ → ℤ) (i h : ℕ) :
    horner r f i h = Thomson.EarlyJet.Packed.code (r:ℤ) (fun j : Fin h => f (i+j.val)) := by
  induction h generalizing i with
  | zero => simp [horner,Thomson.EarlyJet.Packed.code]
  | succ h ih =>
    rw [horner,ih,split_code,mul_comm (r:ℤ)]
    simp only [Fin.val_zero,Fin.val_succ,add_zero,show ∀ n : ℕ, i+1+n = i+(n+1) by omega]

end Thomson.Radix.Panel
#print axioms Thomson.Radix.Panel.centered_eq

-- Begin PairModelPanelSound.lean

namespace Thomson.Radix.Panel.Basis
open Thomson.EarlyJet.Packed Finset
set_option maxHeartbeats 1800000

theorem basis_width (a : Basis) : a.bits < a.width := by unfold width;omega
theorem target_width (a : Basis) : a.scaleTarget < a.width := by unfold width scaleTarget;omega
theorem base_pos (a : Basis) : (0:ℤ) < ↑a.size := Nat.cast_pos.mpr (Nat.pow_pos (by decide))

theorem gram_bound (a : Basis) (h : a.valid) (i j : ℕ) (hi : i < a.n) (hj : j < a.n) :
    2 * |a.gram i j| < (a.size:ℤ) := by
  let t := (2:ℤ)^a.bits
  have h0 : 0 < t := by unfold t; positivity
  have hp (xs : List ℕ) (hv : xs.all (fits a.width a.bits a.n) = true) :
      |(xs.map fun x => a.col x i*a.col x j).sum| ≤ xs.length * (t*t) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.all_cons,Bool.and_eq_true] at hv
      have hf := ih hv.2
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,add_mul,one_mul,add_comm _ (t*t)]
      exact add_le_add (mul_le_mul (read_bound a.basis_width hv.1 hi)
        (read_bound a.basis_width hv.1 hj) (abs_nonneg _) h0.le) hf
  have hx := hp a.cols h.2
  have hc : (a.cols.length:ℤ) < 32768 := by exact_mod_cast h.1
  have hh : (a.size:ℤ) = 262144*(t*t) := by
    unfold size width t
    push_cast
    rw [pow_add,mul_comm 2 a.bits,pow_mul]
    ring
  rw [hh]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℤ) ≤ 2))
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by omega) (by positivity))

theorem target_bound (a : Basis) {x : ℕ} (h : fits a.width a.scaleTarget a.n x = true)
    (j : Fin a.n) : 2 * |read a.width a.scaleTarget x j.val| < (a.size:ℤ) := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (read_bound a.target_width h j.isLt) (by norm_num : (0:ℤ) ≤ 2))
  rw [size,show a.width = a.scaleTarget+2 by unfold width scaleTarget;omega]
  push_cast
  rw [pow_add,mul_comm]
  exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

def encode (a : Basis) {h : ℕ} (f : ℕ → ℕ → ℤ) :=
  Thomson.EarlyJet.Packed.code (a.stride:ℤ) (fun i : Fin h => Thomson.EarlyJet.Packed.code (a.size:ℤ) (fun j : Fin a.n => f i.val j.val))

theorem target_eq (a : Basis) (g : List ℕ)
    (h : g.all (fits a.width a.scaleTarget a.n) = true) :
    a.target g = a.encode (h:=g.length) (a.raw g) := by
  induction g with
  | nil => simp [target,encode,Thomson.EarlyJet.Packed.code]
  | cons z g ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [target,ih h.2,centered_eq a.target_width h.1]
    unfold encode
    simp only [List.length_cons]
    rw [split_code (a.stride:ℤ),mul_comm (a.stride:ℤ)]
    rfl

theorem sum_code {h : ℕ} (b : ℤ) (xs : List ℕ) (f : ℕ → Fin h → ℤ) :
    (xs.map fun x => Thomson.EarlyJet.Packed.code b (f x)).sum = Thomson.EarlyJet.Packed.code b (fun k => (xs.map fun x => f x k).sum) := by
  induction xs with
  | nil => simp [Thomson.EarlyJet.Packed.code]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [Thomson.EarlyJet.Packed.code,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

theorem multiply (a : Basis) (x i h : ℕ) (hx : fits a.width a.bits a.n x = true) :
    horner a.stride (a.col x) i h * centered a.width a.bits a.n x =
    a.encode (h:=h) (fun k j => a.col x (i+k)*a.col x j) := by
  rw [horner_eq,centered_eq a.basis_width hx]
  simp only [encode,Thomson.EarlyJet.Packed.code]
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold col size
  ring

theorem panel_eq (a : Basis) (i h : ℕ) (hv : a.valid) :
    a.panel i h = a.encode (h:=h) (fun k j => a.gram (i+k) j) := by
  unfold panel
  have he : (a.cols.map fun x =>
      horner a.stride (a.col x) i h * centered a.width a.bits a.n x) =
      a.cols.map fun x => a.encode (h:=h) (fun k j => a.col x (i+k)*a.col x j) := by
    exact List.map_congr_left (fun x hx => multiply a x i h (List.all_eq_true.mp hv.2 x hx))
  rw [he]
  unfold encode
  rw [sum_code _ _ (fun x (k : Fin h) =>
    Thomson.EarlyJet.Packed.code (a.size:ℤ) (fun j : Fin a.n => a.col x (i+k.val)*a.col x j.val))]
  apply congrArg (Thomson.EarlyJet.Packed.code (n:=h) (a.stride:ℤ))
  funext k
  exact sum_code _ _ (fun x (j : Fin a.n) => a.col x (i+k.val) * a.col x j.val)

theorem output {a : Basis} (hv : a.valid) {i : ℕ} {g : List ℕ} (hp : a.checked i g)
    (r : ℕ) (hr : r < g.length) (j : ℕ) (hj : j < a.n) :
    a.gram (i+r) j = a.raw g r j := by
  obtain ⟨hs,hg,he⟩ := hp
  rw [panel_eq a _ _ hv,target_eq a _ hg] at he
  have h1 (u : Fin g.length) (v : Fin a.n) :
      2 * |a.gram (i+u.val) v.val| < (a.size:ℤ) :=
    a.gram_bound hv _ _ (by omega) v.isLt
  have h2 (u : Fin g.length) (v : Fin a.n) :
      2 * |a.raw g u.val v.val| < (a.size:ℤ) := by
    have hx : g.getD u.val 0 ∈ g := by
      simpa [List.getD,List.getElem?_eq_getElem u.isLt] using List.getElem_mem u.isLt
    exact a.target_bound (List.all_eq_true.mp hg _ hx) v
  have hh : (a.stride:ℤ) = (a.size:ℤ)^a.n := by rw [stride,Nat.cast_pow]
  have hs' : 0 < (a.stride:ℤ) := by rw [hh];exact pow_pos a.base_pos _
  unfold encode at he
  have hE := code_injective hs' _ _
    (fun u => by rw [hh]; exact code_size a.base_pos _ (h1 u))
    (fun u => by rw [hh]; exact code_size a.base_pos _ (h2 u)) he
  exact congrFun (code_injective a.base_pos _ _ (h1 ⟨r,hr⟩)
    (h2 ⟨r,hr⟩) (congrFun hE ⟨r,hr⟩)) ⟨j,hj⟩

end Thomson.Radix.Panel.Basis
#print axioms Thomson.Radix.Panel.Basis.output

-- Begin PairModelPanelApplication.lean

namespace Thomson.Radix.Panel.Basis
open Thomson.DualCert Finset
noncomputable section
set_option maxHeartbeats 1200000

/-- A sequence of independent strip certificates must be contiguous.
The strip checking formula has no premise about omitted rows. -/
inductive Complete (a : Basis) : ℕ → List ℕ → Prop where
  | nil : Complete a a.n []
  | append {i : ℕ} {g gs : List ℕ} : a.checked i g →
      Complete a (i+g.length) gs → Complete a i (g ++ gs)

theorem from_strips {a : Basis} {i : ℕ} {g : List ℕ} (hv : a.valid)
    (h : a.Complete i g) :
    ∀ r j : ℕ, i+r < a.n → j < a.n → a.gram (i+r) j = a.raw g r j := by
  induction h with
  | nil => intros; omega
  | @append i g gs hc ht ih =>
    intro r j hr hj
    by_cases hl : r < g.length
    · rw [output hv hc r hl j hj]
      simp only [raw,List.getD_eq_getElem?_getD,List.getElem?_append_left hl]
    · rw [show i+r = i+g.length+(r-g.length) by omega,ih _ _ (by omega) hj]
      simp only [raw,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : g.length ≤ r)]

theorem square_sum (a : Basis) {K : ℕ → ℕ → ℝ} (ps : PSDn K a.n) :
    0 ≤ ∑ i ∈ range a.n, ∑ j ∈ range a.n, (a.gram i j:ℝ) * K i j := by
  suffices ∀ xs : List ℕ, 0 ≤ ∑ i ∈ range a.n, ∑ j ∈ range a.n,
    (((xs.map fun x => a.col x i*a.col x j).sum : ℤ):ℝ) * K i j from this a.cols
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,add_mul,sum_add_distrib]
    refine add_nonneg ?_ ih
    have hp := ps (fun i => (a.col x i:ℝ))
    exact hp.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem price_nonneg {a : Basis} (hv : a.valid) {g : List ℕ} (h : a.Complete 0 g)
    {K : ℕ → ℕ → ℝ} (ps : PSDn K a.n) :
    0 ≤ ∑ i ∈ range a.n, ∑ j ∈ range a.n, (a.raw g i j:ℝ) * K i j := by
  refine (a.square_sum ps).trans_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
  have hx := from_strips hv h i j (by simpa using mem_range.mp hi) (mem_range.mp hj)
  rw [Nat.zero_add] at hx
  rw [hx]

end
end Thomson.Radix.Panel.Basis
#print axioms Thomson.Radix.Panel.Basis.price_nonneg

-- Begin PairModelPanelDemo.lean

namespace Thomson.Radix.Panel.F0B2
set_option maxRecDepth 1536
theorem coverage : data.Complete 0 matrix := by
  suffices data.Complete 0 (g0 ++ (g8 ++ (g16 ++ (g24 ++ (g32 ++ (g40 ++ [])))))) from
    by simpa only [matrix,List.append_assoc,List.append_nil] using this
  exact .append price0 (.append price8 (.append price16 (.append price24 (.append price32
    (.append price40 .nil)))))
theorem prices {K : ℕ → ℕ → ℝ} (h : Thomson.DualCert.PSDn K data.n) :
    0 ≤ ∑ i ∈ Finset.range data.n, ∑ j ∈ Finset.range data.n, (data.raw matrix i j:ℝ) * K i j :=
  Basis.price_nonneg ok coverage h
end Thomson.Radix.Panel.F0B2
#print axioms Thomson.Radix.Panel.F0B2.prices
