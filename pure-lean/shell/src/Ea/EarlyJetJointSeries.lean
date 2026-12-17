import EarlyJetJointBudget
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 7600

def exact2 (g : List ℕ) (p q : C) :=
  (fetch g p.val q.val:ℝ)/(R:ℝ)^2 + R2 p q/2
def exact3 (g : List ℕ) (p q r : C) :=
  2*(fetch g p.val (idx q r):ℝ)/(R:ℝ)^2 + Collar.H*R3 p q r
def exact4 (g : List ℕ) (p q r s : C) :=
  2*(fetch g (idx p q) (idx r s):ℝ)/(R:ℝ)^2 +
    ((R2 p q/2 - (2/10^4)*(dead p q:ℝ))*(dead r s:ℝ) +
      (R2 r s/2 - (2/10^4)*(dead r s:ℝ))*(dead p q:ℝ))

theorem dead_size (p q : C) : |(dead p q:ℝ)| ≤ 1 := by simp [dead]; split <;> norm_num

theorem debit2 (g : List ℕ) (p q : C) :
    |(R:ℝ)^2*exact2 g p q - (err2 g p q:ℝ)| ≤ 1 := by
  rw [err2,Int.cast_add,exact2,mul_add,mul_div_cancel₀ _ (pow_pos Rpos 2).ne',
    add_sub_add_left_eq_sub]
  exact loss2 _ _

theorem debit3 (g : List ℕ) (p q r : C) :
    |(R:ℝ)^2*exact3 g p q r - (err3 g p q r:ℝ)| ≤ 1 := by
  change |(R:ℝ)^2*exact3 g p q r - ((2*fetch g p.val (idx q r)+pol3 p q r:ℤ):ℝ)| ≤ 1
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,exact3,mul_add,mul_div_cancel₀ _ (pow_pos Rpos 2).ne',
    add_sub_add_left_eq_sub]
  exact loss3 _ _ _

theorem debit4 (g : List ℕ) (p q r s : C) :
    |(R:ℝ)^2*exact4 g p q r s - (err4 g p q r s:ℝ)| ≤ 2 := by
  have charge (a b c d : C) :
      |(R:ℝ)^2 * ((R2 a b/2 - 2/10^4*(dead a b:ℝ))*(dead c d:ℝ)) -
        (tax a b*dead c d:ℤ)| ≤ 1 := by
    rw [Int.cast_mul,←mul_assoc,←sub_mul,abs_mul]
    exact (mul_le_mul (loss_tax a b) (dead_size c d) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  change |(R:ℝ)^2*exact4 g p q r s -
    ((2*fetch g (idx p q) (idx r s) + (tax p q*dead r s + tax r s*dead p q):ℤ):ℝ)| ≤ 2
  rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat,exact4,mul_add,mul_div_cancel₀ _ (pow_pos Rpos 2).ne',
    add_sub_add_left_eq_sub,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (charge p q r s) (charge r s p q)).trans_eq (by norm_num))

def ε : ℝ := 2/10^11
theorem single {a : ℝ} {x : ℤ} (h : -τ ≤ x ∧ x ≤ τ)
    (ha : |(R:ℝ)^2*a - x| ≤ 1) :
    |a| ≤ ε := by
  have h0 : -(τ:ℝ) ≤ x ∧ (x:ℝ) ≤ τ := by exact_mod_cast h
  rw [abs_le] at ha ⊢
  norm_num [R] at ha;norm_num [τ] at h0;unfold ε
  constructor <;> linarith only [h0,ha]
theorem cyclic {a b c : ℝ} {x y z : ℤ} (h : -τ ≤ x+y+z ∧ x+y+z ≤ τ)
    (ha : |(R:ℝ)^2*a - x| ≤ 2)
    (hb : |(R:ℝ)^2*b - y| ≤ 2)
    (hc : |(R:ℝ)^2*c - z| ≤ 2) :
    |a+b+c| ≤ ε := by
  have h0 : -(τ:ℝ) ≤ x+y+z ∧ (x:ℝ)+y+z ≤ τ := by exact_mod_cast h
  rw [abs_le] at ha hb hc ⊢
  norm_num [R] at ha hb hc;norm_num [τ] at h0;unfold ε
  constructor <;> linarith only [h0,ha,hb,hc]
theorem control2 {g : List ℕ} (h : ok2 g) (p q : C) :
    |exact2 g p q| ≤ ε :=
  single (h p q) (debit2 _ _ _)
theorem control3 {g : List ℕ} (h : ∀ p, ok3 g p) (p q r : C) :
    |exact3 g p q r + exact3 g q r p + exact3 g r p q| ≤ ε :=
  cyclic (h p q r) ((debit3 _ _ _ _).trans (by norm_num))
    ((debit3 _ _ _ _).trans (by norm_num)) ((debit3 _ _ _ _).trans (by norm_num))
theorem control4 {g : List ℕ} (h : ∀ p q, ok4 g p q) (p q r s : C) :
    |exact4 g p q r s + exact4 g p r q s + exact4 g q r p s| ≤ ε :=
  cyclic (h p q r s) (debit4 _ _ _ _ _) (debit4 _ _ _ _ _) (debit4 _ _ _ _ _)

end
end Thomson.EarlyJet.Kro.Joint.Bank
