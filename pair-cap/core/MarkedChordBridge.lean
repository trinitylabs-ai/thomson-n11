import MarkedChordSound

/-! The exact content of the scalar price. No magnitude bound on T_k,
no sign constraint on the shifted Gram terms, and no pricing of the 49
signed coordinates a second time. -/
namespace Thomson.MarkedChord
open Thomson.GridPoly (Poly val val_add val_scale val_mul)
open Thomson.FixedRows (Chunk Terms evalChunk evalTerms)
open Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 700000

def Cheb (x : ℝ) (T : ℕ → ℝ) : Prop :=
  T 0 = 1 ∧ T 1 = x ∧ ∀ n, T (n+2) = 2*x*T (n+1) - T n

private theorem series_aux {x : ℝ} {T : ℕ → ℝ} (ht : Cheb x T) (p : Poly) (n : ℕ) :
    evalChunk T n p =
      val (components p).1 x * T n + val (components p).2 x * T (n+1) := by
  induction p generalizing n with
  | nil => simp [components,evalChunk,val]
  | cons c cs ih =>
    rw [evalChunk,ih (n+1),ht.2.2 n]
    simp only [components,val_add,val_scale,val,Int.cast_zero,Int.cast_neg,
      Int.cast_one,Int.cast_ofNat]
    ring

theorem power_eval {x : ℝ} {T : ℕ → ℝ} (ht : Cheb x T) (p : Poly) :
    val (powerCoeffs p) x = evalChunk T 0 p := by
  rw [series_aux ht p 0]
  simp only [powerCoeffs,val_add,val,Int.cast_zero,ht.1,ht.2.1]
  ring

private theorem eval_append (T : ℕ → ℝ) (m : ℕ) (a b : Chunk) :
    evalChunk T m (a ++ b) = evalChunk T m a + evalChunk T (m+a.length) b := by
  induction a generalizing m with
  | nil => simp [evalChunk]
  | cons v vs ih =>
    rw [List.cons_append,evalChunk,ih,evalChunk,List.length_cons]
    rw [show m+1+vs.length=m+(vs.length+1) by omega,add_assoc]

theorem eval_flatten (T : ℕ → ℝ) (m : ℕ) (t : Terms) :
    evalChunk T m t.flatten = evalTerms T m t := by
  induction t generalizing m with
  | nil => rfl
  | cons a as' ih => rw [List.flatten_cons,eval_append,ih,evalTerms]

theorem native_eval {x : ℝ} {T : ℕ → ℝ} (ht : Cheb x T) :
    val nativeP x = (1+x)*evalChunk T 0 a0 + (1-x)*evalChunk T 0 a1 := by
  rw [nativeP,val_add,val_mul,val_mul,power_eval ht,power_eval ht]
  have e : val [1,-1] x = 1-x := by simp [val,sub_eq_add_neg]
  have f : val [1,1] x = 1+x := by simp [val]
  rw [e,f]

theorem signed_eval {x : ℝ} {T : ℕ → ℝ} (ht : Cheb x T) :
    val residualP x = evalTerms T 1 marked49 := by
  rw [residualP,power_eval ht,evalChunk,eval_flatten]
  simp

/-- Normalization of the B6H marked coordinate in the source certificate. -/
theorem z_eq (d : ℝ) :
    z d = (d - (((L:ℝ)/Q + (H:ℝ)/Q)/2)) / ((((H:ℝ)/Q - (L:ℝ)/Q)/2)) := by
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by decide +kernel)
  have hd : (L:ℝ) < H := Nat.cast_lt.mpr (by decide +kernel)
  unfold z y
  rw [Nat.cast_sub (by decide +kernel : L ≤ H)]
  have hc := sub_pos.mpr hd
  have hs := sub_pos.mpr (div_lt_div_of_pos_right hd hQ)
  field_simp
  ring

theorem price_eq {d : ℝ} {T : ℕ → ℝ} (ht : Cheb (z d) T) :
    price d =
      (((1+z d)*evalChunk T 0 a0 + (1-z d)*evalChunk T 0 a1) / (G:ℝ)
        + ((L:ℝ)/Q) * (evalTerms T 1 marked49 / (three.den:ℝ))) / d := by
  rw [price,grams,signed,← add_div,native_eval ht,signed_eval ht]

end
end Thomson.MarkedChord
#print axioms Thomson.MarkedChord.price_eq
#print axioms Thomson.MarkedChord.z_eq
