import PairModelMerge
import BatchPairTests
import PairModelBridgeD
import PairModelBridgeT
import EdgeLinear

-- Begin PairModelMergeSound.lean

/-! The combination need not be dense, sorted or even canonical. The
checker refuses any row remaining nonzero, even a cancelling pair of
rows. This makes its sufficient condition insensitive to list invariants. -/
namespace Thomson.Radix.Collection
open Thomson.FixedRows
noncomputable section
set_option maxHeartbeats 1000000

theorem join_eval (x : ℕ → ℝ) (n : ℕ) (u v : Vec) :
    value x (join n u v) = value x u + value x v := by
  induction n generalizing u v with
  | zero => exact value_append x u v
  | succ n ih =>
    cases u with
    | nil => simp [join,value]
    | cons a u =>
      obtain ⟨i,t⟩ := a
      cases v with
      | nil => simp [join,value]
      | cons b v =>
        obtain ⟨j,s⟩ := b
        rw [join]
        split
        · simp only [value,ih]
          ring
        · split
          · simp only [value,ih]
            ring
          · have : j=i := by omega
            subst j
            simp only [value,ih,Int.cast_add]
            ring

theorem consecutive_eval (x : ℕ → ℝ) (i : ℕ) (c : Chunk) :
    value x (consecutive i c) = evalChunk x i c := by
  induction c generalizing i with
  | nil => rfl
  | cons t ts ih => rw [consecutive,value,ih,evalChunk]

theorem flatten_eval (x : ℕ → ℝ) (i : ℕ) (c : Terms) :
    value x (flatten i c) = evalTerms x i c := by
  induction c generalizing i with
  | nil => rfl
  | cons t ts ih => rw [flatten,value_append,consecutive_eval,ih,evalTerms]

def price (x : ℕ → ℝ) (a : Arm) := value x a.2 / a.1

def total (x : ℕ → ℝ) : List Arm → ℝ
  | [] => 0
  | s::xs => price x s + total x xs

theorem merge_eval (x : ℕ → ℝ) (den : ℕ) (xs : List Arm) (h : xs.all (per den) = true) :
    value x (merge den xs) = (den:ℝ) * total x xs := by
  induction xs with
  | nil => simp [merge,value,total]
  | cons s xs ih =>
    obtain ⟨d,v⟩ := s
    simp only [List.all_cons, Bool.and_eq_true,per,beq_iff_eq,decide_eq_true_eq] at h
    have hpos : (0:ℝ) < d := Nat.cast_pos.mpr h.1.1
    have hm : ((den/d:ℕ):ℝ) * d = (den:ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.1.2)
    rw [merge,join_eval,value_scale,ih h.2,total,price,mul_add]
    simp only [Int.cast_natCast]
    congr 1
    rw [← mul_div_assoc,eq_div_iff hpos.ne']
    calc
      _ = ((den/d:ℕ):ℝ)*d*value x v := by ring
      _ = _ := by rw [hm]

theorem zero_eval (x : ℕ → ℝ) (xs : Vec) (h : xs.all (fun a => a.2 == 0) = true) :
    value x xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,t⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [value,h.1,ih h.2]

theorem tested (x : ℕ → ℝ) {den : ℕ} {xs : List Arm} (h : test den xs) :
    total x xs = 0 := by
  have hv := zero_eval x _ h.2.2
  rw [merge_eval x den xs h.2.1] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_pos.mpr h.1).ne'

theorem dense_eval (r : Row) (x y : ℕ → ℝ) (h0 : x 0 = 1) (h : ∀ i > 0, x i = y i) :
    price x (r.den,dense r) = r.value y := by
  have ch (i : ℕ) (hi : 0 < i) (v : Chunk) : evalChunk x i v = evalChunk y i v := by
    induction v generalizing i with
    | nil => rfl
    | cons n ns ih => rw [evalChunk,evalChunk,h _ hi,ih _ (by omega)]
  have tm (i : ℕ) (hi : 0 < i) (v : Terms) : evalTerms x i v = evalTerms y i v := by
    induction v generalizing i with
    | nil => rfl
    | cons n ns ih => rw [evalTerms,evalTerms,ch _ hi,ih _ (by omega)]
  simp only [price,dense,Row.value,value,h0,flatten_eval,mul_one,tm 1 (by decide)]

end
end Thomson.Radix.Collection
#print axioms Thomson.Radix.Collection.tested
#print axioms Thomson.Radix.Collection.dense_eval

-- Begin PairModelBridgeSound.lean

/-! Coupling of the two exact residual arms to the pending mathematical
comparisons. Both vectors are fixed, including the constant terms.
A component is not a window proof until the corresponding price is shown. -/
namespace Thomson.Radix.Collection.B6
open Thomson.PairModel Thomson.FixedRows.B6 Thomson.PairEdge
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400

def DX (p : Config) (e : Edge) := withOne (Dval p e)
def TX (p : Config) (e : Edge) := withOne (Tval p e)

theorem remainingD (p : Config) (e : Edge) :
    four.value (Dval p e) + (price (DX p e) (denomD,directD) +
      (price (DX p e) shared_d + (price (DX p e) constant + (price (DX p e) chord +
      (price (DX p e) det + (price (DX p e) kernel + (price (DX p e) localD +
      (-energy p / 2 + 0)))))))) = 0 := by
  have hx : price (DX p e) (2,[(3934,-55)]) = -energy p / 2 := by
    change (((-55:ℤ):ℝ) * nu p 0 + 0) / ((2:ℕ):ℝ) = _
    rw [← nu_obj]
    push_cast
    ring
  have h := tested (DX p e) collectedD
  simp only [armsD,total,hx,dense_eval four (DX p e) (Dval p e) rfl
    (fun i hi => if_neg (by omega))] at h
  exact h

theorem remainingT (p : Config) (e : Edge) :
    three.value (Tval p e) + (price (TX p e) (denomT,directT) +
      (price (TX p e) shared_t + (price (TX p e) triple + (-energy p / 2 + 0)))) = 0 := by
  have hx : price (TX p e) (2,[(551,-55)]) = -energy p / 2 := by
    change (((-55:ℤ):ℝ) * nu p 0 + 0) / ((2:ℕ):ℝ) = _
    rw [← nu_obj]
    push_cast
    ring
  have h := tested (TX p e) collectedT
  simp only [armsT,total,hx,dense_eval three (TX p e) (Tval p e) rfl
    (fun i hi => if_neg (by omega))] at h
  exact h

theorem exact_identity (p : Config) (e : Edge) :
    directPrice p e + (price (DX p e) shared_d + price (TX p e) shared_t) +
    price (DX p e) constant + price (DX p e) chord + price (DX p e) det +
    price (DX p e) kernel + price (DX p e) localD + price (TX p e) triple = energy p := by
  change (four.value (Dval p e) + three.value (Tval p e) +
    price (DX p e) (denomD,directD) + price (TX p e) (denomT,directT)) + _ + _ + _ + _ +
      _ + _ + _ = _
  linear_combination remainingD p e + remainingT p e

/-- The explicit residual of the remaining proof obligation, divided along
the actual kernels and determinant ideal. No unconstrained coordinate is
silently substituted for a physical moment. -/
theorem project (p : Config) (e : Edge)
    (hshare : price (DX p e) shared_d + price (TX p e) shared_t = 0)
    (hmass : price (DX p e) constant = 0)
    (hchord : price (DX p e) chord = 0)
    (hdet : price (DX p e) det = 0)
    (hkernel : 0 ≤ price (DX p e) kernel)
    (hlocal : 0 ≤ price (DX p e) localD)
    (htriple : 0 ≤ price (TX p e) triple) :
    directPrice p e ≤ energy p := by
  have h := exact_identity p e
  rw [hshare,hmass,hchord,hdet,add_zero,add_zero,add_zero,add_zero] at h
  exact (le_add_of_nonneg_right hkernel |>.trans (le_add_of_nonneg_right hlocal)
    |>.trans (le_add_of_nonneg_right htriple)).trans_eq h

end
end Thomson.Radix.Collection.B6
#print axioms Thomson.Radix.Collection.B6.exact_identity
#print axioms Thomson.Radix.Collection.B6.project
