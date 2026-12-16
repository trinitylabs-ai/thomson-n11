import FixedRows
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Physical meaning of the shared error check. Chunking never resets the
feature index. Tail, sign and off-by-one errors thus change the statement. -/
namespace Thomson.FixedRows
noncomputable section

def evalChunk (x : ℕ → ℝ) : ℕ → Chunk → ℝ
  | _, [] => 0
  | i, c::cs => (c:ℝ)*x i + evalChunk x (i+1) cs

def evalTerms (x : ℕ → ℝ) : ℕ → Terms → ℝ
  | _, [] => 0
  | i, c::cs => evalChunk x i c + evalTerms x (i+c.length) cs

theorem evalChunk_lb (x : ℕ → ℝ) (hx : ∀ j, |x j| ≤ 1) (i : ℕ) (c : Chunk) :
    -(debit c : ℝ) ≤ evalChunk x i c := by
  induction c generalizing i with
  | nil => simp [debit,evalChunk]
  | cons n ns ih =>
    have h : |(n:ℝ)*x i| ≤ (n.natAbs : ℝ) := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      simpa using mul_le_mul_of_nonneg_left (hx i) (abs_nonneg (n:ℝ))
    have e : debit (n::ns) = n.natAbs + debit ns := by simp [debit]
    rw [evalChunk, e, Int.cast_add, Int.cast_natCast, neg_add]
    exact add_le_add (abs_le.mp h).1 (ih _)

theorem evalTerms_lb (x : ℕ → ℝ) (hx : ∀ j, |x j| ≤ 1) (i : ℕ) (c : Terms) :
    -(payment c : ℝ) ≤ evalTerms x i c := by
  induction c generalizing i with
  | nil => simp [payment,evalTerms]
  | cons n ns ih =>
    have e : payment (n::ns) = debit n + payment ns := by simp [payment]
    rw [evalTerms,e, Int.cast_add, neg_add]
    exact add_le_add (evalChunk_lb x hx _ n) (ih _)

theorem evalTerms_append (x : ℕ → ℝ) (a b : Terms) (i : ℕ) :
    evalTerms x i (a++b) = evalTerms x i a + evalTerms x (i+size a) b := by
  induction a generalizing i with
  | nil => simp [evalTerms,size]
  | cons n ns ih => simp [evalTerms,ih, size, add_assoc]

def Row.value (r : Row) (x : ℕ → ℝ) :=
  ((r.base:ℝ) + evalTerms x 1 r.coeff) / r.den

def Row.lower (r : Row) := (paid r:ℝ) / r.den

theorem Row.lower_le (r : Row) {x : ℕ → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    r.lower ≤ r.value x := by
  unfold lower value paid
  rw [Int.cast_sub, sub_eq_add_neg]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (evalTerms_lb x hx _ _)) (by positivity)

/-- One joint transfer for all coefficient rows. A pair window or a
radial control can charge an arbitrary number of further signed terms. -/
def units (z : Int) : ℝ := (z:ℝ) / 10^25
theorem units_add (a b : Int) : units (a+b) = units a + units b := by
  simp only [units, Int.cast_add, add_div]
theorem units_mono {a b : Int} (h : a ≤ b) : units a ≤ units b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)

theorem check_sound {a b : Row} {z : Int} (h : check a b z)
    (ha : 0 < a.den) (hb : 0 < b.den) :
    (40596450508190617 : ℝ)/10^15 + units z ≤ a.lower + b.lower := by
  have A : (0:ℝ) < a.den := Nat.cast_pos.mpr ha
  have B : (0:ℝ) < b.den := Nat.cast_pos.mpr hb
  unfold check denominator numerator scale U15 at h
  have e := (Int.cast_le (R := ℝ)).mpr h
  push_cast at e
  unfold units Row.lower
  have hn : (40596450508190617 : ℝ)/10^15 + (z:ℝ)/10^25 =
      ((z:ℝ) + 40596450508190617*10^10) / 10^25 := by ring
  rw [hn,div_add_div _ _ A.ne' B.ne',div_le_div_iff₀ (by norm_num) (mul_pos A B)]
  rw [mul_comm ((a.den : ℕ):ℝ) (paid b:ℝ)]
  norm_num at e ⊢
  exact e

end
end Thomson.FixedRows
#print axioms Thomson.FixedRows.evalTerms_lb
#print axioms Thomson.FixedRows.check_sound
