import EarlyJetJointPanel
import EarlyJetJointBits
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packed
open Thomson.Radix.Panel (read fits centered)
open Input (read_bound centered_eq)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

theorem pos : (0:ℤ) < src := by decide +kernel
theorem left {c : Col} (hc : good c = true) {i : ℕ} (hi : i < 380) :
    |lookup c i| ≤ 2^bits := by
  simp only [good,Bool.and_eq_true] at hc
  unfold lookup
  split
  · exact read_bound (by decide : bits < lane) hc.1.2 (by assumption)
  exact read_bound (by decide : bits < lane) hc.2 (by omega)

theorem bias (c : Col) (hc : good c = true) :
    padded c = code (src:ℤ) (fun i : Fin 380 => lookup c i.val) := by
  simp only [good,Bool.and_eq_true] at hc
  unfold padded
  rw [centered_eq (by decide : bits < lane) hc.1.2,centered_eq (by decide : bits < lane) hc.2]
  change _ = ∑ i : Fin (19+361), lookup c i.val * (src:ℤ)^i.val
  rw [Fin.sum_univ_add]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd,lookup,if_pos i.isLt]
    rfl
  unfold code
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.val_natAdd,lookup,if_neg (show ¬ 19+j.val<19 by omega),
    Nat.add_sub_cancel_left,pow_add,src]
  ring

theorem signedBound {cs : List Col} (hv : valid cs) {i j : ℕ} (hi : i < 380) (hj : j < 380) :
    2*|gram cs i j| < (src:ℤ) := by
  have h (l : List Col) (hl : l.all good = true) :
      |gram l i j| ≤ (l.length:ℤ)*(2^bits*2^bits) := by
    induction l with
    | nil => simp [gram]
    | cons c l ih =>
      rw [List.all_cons,Bool.and_eq_true] at hl
      have h1 := left hl.1 hi
      have h2 := left hl.1 hj
      have h0 : |c.1| ≤ 1 := by
        simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hl
        exact abs_le.mpr hl.1.1.1
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      refine (abs_add_le (c.1*lookup c i*lookup c j) (gram l i j)).trans (add_le_add ?_ (ih hl.2))
      rw [abs_mul,abs_mul]
      exact mul_le_mul
        ((mul_le_mul h0 h1 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _))
        h2 (abs_nonneg _) (by positivity)
  have hn : (cs.length:ℤ) ≤ 1024 := by exact_mod_cast hv.1.le
  have e := (h cs hv.2).trans (mul_le_mul_of_nonneg_right hn (by positivity))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℤ) ≤ 2))
    (by decide +kernel)

theorem targetBound {x : ℕ} (h : fits lane cb 380 x = true)
    (j : Fin 380) : 2*|read lane cb x j.val| < (src:ℤ) :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (read_bound (by decide : cb < lane) h j.isLt)
    (by norm_num : (0:ℤ) ≤ 2)) (by decide +kernel)

theorem horner_eq (r : ℕ) (f : ℕ → ℤ) (i h : ℕ) :
    Thomson.Radix.Panel.horner r f i h = code (r:ℤ) (fun j : Fin h => f (i+j.val)) := by
  induction h generalizing i with
  | zero => simp [Thomson.Radix.Panel.horner,code]
  | succ h ih =>
    rw [Thomson.Radix.Panel.horner,ih,split_code,mul_comm (r:ℤ)]
    simp only [Fin.val_zero,Fin.val_succ,add_zero,show ∀ n : ℕ, i+1+n = i+(n+1) by omega]

def matrixCode (h : ℕ) (f : ℕ → ℕ → ℤ) :=
  code (pitch:ℤ) (fun i : Fin h => code (src:ℤ) (fun j : Fin 380 => f i.val j.val))

theorem target_eq (g : List ℕ) (h : g.all (fits lane cb 380) = true) :
    target g = matrixCode g.length (fetch g) := by
  induction g with
  | nil => simp [target,matrixCode,code]
  | cons z g ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [target,ih h.2,centered_eq (by decide : cb < lane) h.1]
    unfold matrixCode
    simp only [List.length_cons]
    rw [split_code (pitch:ℤ),mul_comm (pitch:ℤ)]
    rfl

theorem one (x : Col) (i h : ℕ) (hx : good x = true) :
    contribution i h x =
    matrixCode h (fun k j => x.1*lookup x (i+k)*lookup x j) := by
  rw [contribution,horner_eq,bias _ hx]
  simp only [matrixCode,code]
  rw [mul_sum _ _ x.1,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem strips (l : List Col) (i h : ℕ) (hv : l.all good = true) :
    result l i h = matrixCode h (fun k j => gram l (i+k) j) := by
  induction l with
  | nil => simp [result,gram,matrixCode,code]
  | cons x t ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    change contribution i h x + result t i h = _
    rw [ih hv.2,one x i h hv.1]
    simp only [gram,matrixCode,code,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

end Thomson.EarlyJet.Kro.Joint.Bank
