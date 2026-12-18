import ScalarProof
import Sound260

/- One reusable price bank for each univariate Coulomb/Legendre residual. -/
namespace Thomson.Graph18.Joined
open Real Thomson.Price13 Thomson.Price13.Poly Thomson.Graph18.Fixed
set_option maxHeartbeats 3700000
set_option maxRecDepth 9000
def D : ℤ := 128*2^100
def S : ℤ := 1000000

/-- A half edge gets the Coulomb term and its two harmonic charges once. -/
noncomputable def cutPay (p : P) (t : ℝ) : ℝ :=
  (S:ℝ)/2 * (1 / √(2-2*t) - val t p / D)

structure Line where
  slope : ℤ
  base : ℤ
  low : ℤ
  high : ℤ
  proof : Tree

def ask (p : P) (e : Line) : P :=
  plus (scale S p) [2*D*e.base,2*D*e.slope]
def poly (p : P) (e : Line) : P :=
  plus [(S*D)^2] (prodP [-2,2] (prodP (ask p e) (ask p e)))

def checkLine (p : P) (X : I) (e : Line) : Bool :=
  decide (e.low*Q ≤ X.a*den ∧ X.b*den ≤ e.high*Q ∧ e.high < den) &&
  test (clear (poly p e)) e.low e.high e.proof

theorem checkLine_ok {p : P} {X : I} {e : Line} {t : ℝ} (ht : X.ok t)
    (he : checkLine p X e = true) :
    (e.base:ℝ) + (e.slope:ℝ)*t ≤ cutPay p t := by
  rw [checkLine,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨l,u,d⟩,hv⟩ := he
  have l' : (e.low:ℝ)*Q ≤ (X.a:ℝ)*den := by exact_mod_cast l
  have u' : (X.b:ℝ)*den ≤ (e.high:ℝ)*Q := by exact_mod_cast u
  have d' : (e.high:ℝ) < den := by exact_mod_cast d
  rw [qeq] at l' u'
  have denpos : (0:ℝ) < den := by norm_num [den]
  have lt : (e.low:ℝ) ≤ (den:ℝ)*t := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^72)
    linarith only [l',mul_le_mul_of_nonneg_right ht.1 denpos.le]
  have ut : (den:ℝ)*t ≤ e.high := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^72)
    linarith only [u',mul_le_mul_of_nonneg_right ht.2 denpos.le]
  have t1 : t < 1 := by
    apply lt_of_mul_lt_mul_left _ denpos.le
    simpa only [mul_one] using ut.trans_lt d'
  have hp : 0 < 2-2*t := by linarith only [t1]
  have vv := mul_nonneg denpos.le (checkVal ((den:ℝ)*t) _ _ hv lt ut)
  rw [clVal] at vv
  have nn : 0 ≤ val t (poly p e) := nonneg_of_mul_nonneg_right vv (by positivity)
  have id : val t (poly p e) =
      ((S:ℝ)*D)^2 - (2-2*t)*(val t (ask p e))^2 := by
    simp only [poly,sumVal,prVal,val,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_mul]
    ring
  rw [id] at nn
  have sq : (val t (ask p e) * √(2-2*t))^2 ≤ ((S:ℝ)*D)^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le,mul_comm]
    exact sub_nonneg.mp nn
  have cut := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    (le_of_sq_le_sq sq (by norm_num [S,D]))
  rw [ask,sumVal,scVal,val,val,val] at cut
  unfold cutPay
  norm_num [S,D,div_eq_mul_inv] at cut ⊢
  linarith only [cut]

inductive Bank where
  | empty
  | node (price : Option Line) (left right : Bank)

def Bank.item : Bank → Option Line
  | .empty => none
  | .node m _ _ => m
def Bank.l : Bank → Bank
  | .empty => .empty
  | .node _ a _ => a
def Bank.r : Bank → Bank
  | .empty => .empty
  | .node _ _ b => b

def validItem (p : P) (X : I) (v : Option Line) : Bool :=
  match v with
  | none => true
  | some e => checkLine p X e
def Bank.valid (p : P) (X : I) : Bank → Bool
  | .empty => true
  | .node m a b => validItem p X m && Bank.valid p (lo X) a && Bank.valid p (hi X) b

variable {p : P} {X : I} {b : Bank}
theorem subbank (v : Bank.valid p X b = true) :
    validItem p X b.item = true ∧ Bank.valid p (lo X) b.l = true ∧
    Bank.valid p (hi X) b.r = true := by
  cases b <;> simp only [Bank.valid,Bank.item,Bank.l,Bank.r,Bool.and_eq_true,and_assoc] at v ⊢
  · exact ⟨rfl, trivial, trivial⟩
  · exact v

theorem item_ok {t : ℝ} {e : Line} (v : Bank.valid p X b = true)
    (h : b.item = some e) (ht : X.ok t) :
    (e.base:ℝ) + (e.slope:ℝ)*t ≤ cutPay p t := by
  have s := (subbank v).1
  rw [h] at s
  exact checkLine_ok ht s
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.checkLine_ok
