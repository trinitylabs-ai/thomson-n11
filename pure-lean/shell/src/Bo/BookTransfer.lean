import Book
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Five normalized error budgets. Physical row estimates and the
    original case-to-record registration enter as explicit premises. -/
set_option Elab.async false
namespace FeeBook

/-- d, s, f already include the inherited nonnegative pricing factor.
    d is signed, s bounds variable terms, and f covers assembly. -/
def Fits (v : Nat × Nat) (m d s f : ℝ) : Prop :=
  0 < m ∧
  262144*d + 262144*m ≤ (v.1 : ℝ)*m ∧
  262144*s ≤ (v.2 : ℝ)*m ∧
  262144*f ≤ m

theorem budget (v : Nat × Nat) (validFee : v.1 + v.2 + 1 < 524288)
    {m d s f : ℝ} (fits : Fits v m d s f) : d+s+f < m := by
  rcases fits with ⟨hm,hd,hs,hf⟩
  have h : (v.1 : ℝ) + (v.2 : ℝ) + 1 < 524288 := by exact_mod_cast validFee
  have he := mul_lt_mul_of_pos_right h hm
  linarith only [he,hd,hs,hf]

theorem changed (p : Piece) (i : Nat) (h : 3 ≤ code p i)
    (m d s f : ℝ)
    (assign : ∀ v, book[code p i - 3]? = some v → Fits v m d s f) :
    d+s+f < m := by
  obtain ⟨v, hv, safe⟩ := valid p i h
  exact budget v safe (assign v hv)

/-- Pointwise transfer to a physical objective. The signed constant is
    charged once. The variable contribution can have either sign. -/
theorem transfer {X : Type*} (p : Piece) (i : Nat) (h : 3 ≤ code p i)
    (m d s f target : ℝ)
    (assign : ∀ v, book[code p i - 3]? = some v → Fits v m d s f)
    (region : X → Prop) (objective old varLoss assembly : X → ℝ)
    (oldPrice : ∀ x, region x → target + m ≤ old x)
    (perturb : ∀ x, region x → old x - (d + varLoss x + assembly x) ≤ objective x)
    (support : ∀ x, region x → |varLoss x| ≤ s)
    (rowError : ∀ x, region x → assembly x ≤ f) :
    ∀ x, region x → target < objective x := by
  have b := changed p i h m d s f assign
  intro x hx
  have v := (le_abs_self _).trans (support x hx)
  linarith only [b, oldPrice x hx, perturb x hx, v, rowError x hx]

/-- Code 0 is an unchanged OBBT endpoint. Codes 1 and 2 are unchanged
    energy records. The five templates are codes 3 through 7. -/
def gate (energy : Bool) (target paid : ℝ) : Prop :=
  if energy then target < paid else target ≤ paid

structure Binding where
  energy : Bool
  target : ℝ
  paid : ℝ
  m : ℝ
  d : ℝ
  s : ℝ
  f : ℝ

def Registered (p : Piece) (i : Nat) (x : Binding) : Prop :=
  if code p i < 3 then
    x.energy = decide (code p i ≠ 0) ∧ gate x.energy x.target x.paid
  else
    (∀ v, book[code p i - 3]? = some v → Fits v x.m x.d x.s x.f) ∧
    x.target + x.m - (x.d + x.s + x.f) ≤ x.paid

theorem registered_gate (p : Piece) (i : Nat) (x : Binding) (hr : Registered p i x) :
    gate x.energy x.target x.paid := by
  unfold Registered at hr
  split at hr
  · exact hr.2
  · rename_i h
    have b := changed p i (Nat.le_of_not_gt h) x.m x.d x.s x.f hr.1
    have strict : x.target < x.paid := by linarith only [b,hr.2]
    unfold gate
    split
    · exact strict
    · exact strict.le

theorem all_registered_gates (x : Piece → Nat → Binding)
    (registered : ∀ p ∈ pieces, ∀ i < p.n, Registered p i (x p i)) :
    ∀ p ∈ pieces, ∀ i < p.n, gate (x p i).energy (x p i).target (x p i).paid := by
  intro p hp i hi
  exact registered_gate p i (x p i) (registered p hp i hi)

#print axioms budget
#print axioms transfer
#print axioms all_registered_gates
end FeeBook
