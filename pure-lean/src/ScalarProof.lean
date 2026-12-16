import Scalar
namespace Thomson.Price13.Poly
open Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
noncomputable section
def val (t : ℝ) : P → ℝ
  | [] => 0
  | a::p => a + t * val t p
variable (t : ℝ)
theorem sumVal (p q : P) : val t (plus p q) = val t p + val t q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q => rw [plus,val,ih,val,val,Int.cast_add]; ring
theorem scVal (a : ℤ) (p : P) : val t (scale a p) = (a:ℝ) * val t p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih =>
    change val t ((a*b)::scale a p) = _
    rw [val,ih,val,Int.cast_mul]; ring
theorem prVal (p q : P) : val t (prodP p q) = val t p * val t q := by
  induction p with
  | nil => simp [prodP,val]
  | cons a p ih => rw [prodP,sumVal,scVal,val,ih,val,Int.cast_zero]; ring
theorem shVal (k : ℤ) (p : P) : val t (shift k p) = val (k+t) p := by
  induction p with
  | nil => simp [shift,val]
  | cons a p ih =>
    rw [shift]
    rw [sumVal,sumVal,scVal,val,val,val,ih,val,Int.cast_zero];ring
theorem clVal (p : P) :
    (den:ℝ)*val (den*t) (clear p) = (den:ℝ)^p.length * val t p := by
  induction p with
  | nil => simp [clear,val]
  | cons a p ih =>
    rw [clear,val,Int.cast_mul,Int.cast_pow,List.length_cons,val,pow_succ]
    linear_combination (den:ℝ)*t*ih

theorem lowVal {t : ℝ} (p : P) {w : ℤ} (h0 : 0 ≤ t) (h : t ≤ w) :
    (lower w p:ℝ) ≤ val t p := by
  induction p with
  | nil => simp [val,lower]
  | cons a p ih =>
    rw [val,lower,Int.cast_add,Int.cast_min,Int.cast_zero,Int.cast_mul]
    apply add_le_add (le_refl _)
    rcases le_total 0 (lower w p:ℝ) with hp|hp
    · exact min_le_of_left_le (mul_nonneg h0 (hp.trans ih))
    · apply min_le_of_right_le
      rw [mul_comm]
      exact (mul_le_mul_of_nonpos_right h hp).trans (mul_le_mul_of_nonneg_left ih h0)

theorem checkVal (p : P) (u : Tree) {a b : ℤ} (hw : test p a b u = true)
    (ha : a ≤ t) (hb : t ≤ b) : 0 ≤ val t p := by
  induction u generalizing a b with
  | leaf =>
    rw [test,decide_eq_true_eq] at hw
    have bound := lowVal (shift a p) (w:=b-a) (sub_nonneg.mpr ha)
      (by rw [Int.cast_sub]; linarith)
    rw [shVal, show (a:ℝ)+(t-a) = t by ring] at bound
    exact (show (0:ℝ) ≤ lower (b-a) (shift a p) by exact_mod_cast hw).trans bound
  | split l r lh rh =>
    rw [test,Bool.and_eq_true] at hw
    rcases le_total t (((a+b)/2:ℤ):ℝ) with h|h
    · exact lh hw.1 ha h
    · exact rh hw.2 h hb
theorem repVal {k : ℕ} (hk : k < 8) : val t (rep k) = 128 * leg (k+1) t := by
  interval_cases k <;> norm_num [rep,leg,val] <;> ring
theorem tsVal (r : List ℤ) (is : List ℕ) (h : ∀ k ∈ is, k < 8) :
    val t (totalP r is) = 128 * (is.map (fun k => (r.getD k 0:ℝ)*leg (k+1) t)).sum := by
  induction is with
  | nil => simp [totalP,val]
  | cons i is ih =>
    rw [totalP,sumVal,scVal,repVal t (h i (by simp)),ih (by intro k hk;exact h k (by simp [hk])),
        List.map_cons,List.sum_cons];ring
theorem valTarget (e : NonPrice) (he : (globalRow rates e.a e.b).length = 8) :
    val t (target e) = 128 * ((charge e.target:ℝ) + 2 * 10^20 * series (globalRow rates e.a e.b) t) := by
  unfold target
  dsimp only
  rw [sumVal,scVal,tsVal _ _ _ (by intro k hk;rw [he] at hk; exact List.mem_range.mp hk),val,val]
  unfold series
  push_cast
  ring
theorem valSurplus (e : NonPrice) :
    val t (surplus e) = (a0:ℝ)^2 - (2-2*t) * (val t (target e))^2 := by
  simp only [surplus,sumVal,prVal,val,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
  ring

theorem flex {e : NonPrice} (he : (globalRow rates e.a e.b).length = 8)
    (hw : 0 ≤ val (den*t) (clear (surplus e))) (h1 : (den:ℝ)*t < den) :
    (charge e.target:ℝ) ≤ unitScale * (1 / √(2-2*t)) -
      2*10^20 * series (globalRow rates e.a e.b) t := by
  have hd : (0:ℝ) < den := by norm_num [den]
  have ht : 0 < 2 - 2*t := by
    have ht' : t < 1 := lt_of_mul_lt_mul_left (show (den:ℝ)*t < den*1 by simpa using h1) hd.le
    linarith
  have hq : 0 ≤ (den:ℝ)*val (den*t) (clear (surplus e)) := mul_nonneg hd.le hw
  rw [clVal] at hq
  have h := nonneg_of_mul_nonneg_right hq (by positivity)
  rw [valSurplus] at h
  have h2 : (val t (target e) * √(2-2*t))^2 ≤ (a0:ℝ)^2 := by
    rw [mul_pow,sq_sqrt ht.le,mul_comm]; exact sub_nonneg.mp h
  have h3 := le_of_sq_le_sq h2 (by norm_num [a0])
  have h4 := (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr h3
  rw [valTarget t _ he] at h4
  have h5 : (a0:ℝ) = 128*unitScale := by norm_num [a0,unitScale]
  rw [h5,div_eq_mul_inv] at h4
  rw [one_div]
  linarith only [h4]
theorem support {k : ℕ} {w : Tree} (good : valid k w = true)
    (hl : ((rates.others.getD k default).low:ℝ) ≤ den*t)
    (hh : (den:ℝ)*t ≤ (rates.others.getD k default).high) :
    let e := rates.others.getD k default
    (charge e.target:ℝ) ≤ unitScale * (1 / √(2-2*t)) -
      2*10^20 * series (globalRow rates e.a e.b) t := by
  let e := rates.others.getD k default
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good
  have hi : (e.high:ℝ) < den := by exact_mod_cast good.1.1
  exact flex t (e:=e) good.1.2 (checkVal _ _ _ good.2 hl hh) (hh.trans_lt hi)
end
end Thomson.Price13.Poly
#print axioms Thomson.Price13.Poly.support
