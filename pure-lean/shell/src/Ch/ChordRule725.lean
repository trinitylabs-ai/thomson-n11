import ChordLite725
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Laurent725
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option Elab.async true
noncomputable section
def bin (u v : ℝ) : List ℤ → ℝ
  | [] => 0
  | x::xs => x * u ^ xs.length + v * bin u v xs
def eval (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | x::xs => x + t * eval t xs
theorem plus_len (p q : List ℤ) (h : p.length = q.length) :
    (plus p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [plus,List.length_cons,ih _ h]
theorem prod_len (l h : ℤ) (p : List ℤ) :
    (prod l h p).length = p.length+1 := by
  rw [prod,plus_len _ _ (by simp)]
  simp
theorem power_len (m : ℕ) : (power m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [power,prod_len,ih]
theorem trans_len (l h : ℤ) (p : List ℤ) : (transform l h p).length = p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [transform,plus_len _ _ (by rw [List.length_map,power_len,prod_len,ih])]
    rw [List.length_map,power_len,List.length_cons]

variable (u v : ℝ)
theorem bin_plus (p q : List ℤ) (h : p.length = q.length) :
    bin u v (plus p q) = bin u v p + bin u v q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [plus,bin]
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [plus,bin,plus_len _ _ h,ih q h,bin,bin,h,Int.cast_add]
      ring

theorem bin_mul (p : List ℤ) (c : ℤ) :
    bin u v (p.map fun a => c*a) = c * bin u v p := by
  induction p with
  | nil => simp [bin]
  | cons a p ih =>
    rw [List.map_cons,bin,List.length_map,ih,bin,Int.cast_mul]
    ring
theorem bin_snoc (p : List ℤ) :
    bin u v (p ++ [0]) = u * bin u v p := by
  induction p with
  | nil => simp [bin]
  | cons a p ih =>
    rw [List.cons_append,bin,ih,List.length_append,List.length_singleton,pow_succ,bin]
    ring
theorem bin_prod (p : List ℤ) (l h : ℤ) :
    bin u v (prod l h p) = (l*u+h*v)*bin u v p := by
  rw [prod,bin_plus _ _ _ _ (by simp),bin_snoc,bin_mul,bin,bin_mul]
  push_cast
  ring
theorem bin_pow (n : ℕ) (hu : u+v=1) : bin u v (power n) = 1 := by
  induction n with
  | zero => simp [power,bin]
  | succ m ih => simp [power,bin_prod,ih,hu]
theorem transformed (l h : ℤ) (p : List ℤ) (hu : u+v=1) :
    bin u v (transform l h p) = eval (l*u+h*v) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hp := trans_len l h p
    rw [transform,bin_plus _ _ _ _ (by rw [List.length_map,power_len,prod_len,hp]),
      bin_mul,bin_pow _ _ _ hu,bin_prod,ih,eval,mul_one]

theorem bin_nn (p : List ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : p.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ bin u v p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [bin]
    exact add_nonneg (mul_nonneg (show (0:ℝ) ≤ (x:ℝ) by exact_mod_cast hp.1) (pow_nonneg hu _))
      (mul_nonneg hv (ih hp.2))

theorem eval_nn {l h : ℤ} (lh : l < h) {t : ℝ} (a : l ≤ t) (b : t ≤ h)
    (p : List ℤ) (hp : allPos l h p = true) : 0 ≤ eval t p := by
  let u : ℝ := (h-t)/(h-(l:ℝ))
  let v : ℝ := (t-l)/(h-(l:ℝ))
  have d : 0 < (h:ℝ)-l := sub_pos.mpr (Int.cast_lt.mpr lh)
  have o : u+v=1 := by
    unfold u v
    rw [←add_div,div_eq_iff d.ne']
    ring
  have m : l*u+h*v = t := by
    unfold u v
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_eq_iff d.ne']
    ring
  have r := bin_nn u v (transform l h p) (div_nonneg (sub_nonneg.mpr b) d.le)
    (div_nonneg (sub_nonneg.mpr a) d.le) hp
  rwa [transformed _ _ _ _ _ o,m] at r

theorem ev_scale (t : ℝ) (v : List ℤ) :
    (Q:ℝ)*eval (Q*t) (scale v) = (Q:ℝ)^v.length * eval t v := by
  induction v with
  | nil => simp [eval,scale]
  | cons x xs ih =>
    rw [scale,eval,eval,List.length_cons,pow_succ,Int.cast_mul,Int.cast_pow]
    linarith only [congrArg (fun y : ℝ => (Q:ℝ)*t*y) ih]

theorem ev_adjust (t : ℝ) (v : List ℤ) (p : ℤ) (hv : v.length=10) :
    eval t (adjust p v) = eval t v - p*t := by
  cases v with
  | nil => simp at hv
  | cons a v =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      simp only [adjust,eval,Int.cast_sub]
      ring

def price (p : Pair) (x : ℝ) := eval x p.a / ((p.den:ℝ)*x)
theorem valid (p : Pair) (hp : pass p = true) {t : ℝ}
    (a : (p.l:ℝ) ≤ Q*t) (b : (Q:ℝ)*t ≤ p.h) :
    (p.given:ℝ) ≤ price p t := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨d,l,w,n⟩,hp⟩ := hp
  have q : (0:ℝ) < Q := by norm_num [Q]
  have r : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (Int.cast_pos.mpr l) a) q.le
  rw [price,le_div_iff₀ (mul_pos (Int.cast_pos.mpr d) r)]
  have m := eval_nn w a b _ hp
  have e := mul_nonneg q.le m
  rw [ev_scale] at e
  have o := nonneg_of_mul_nonneg_right e (pow_pos q _)
  rw [ev_adjust _ _ _ n,Int.cast_mul] at o
  linarith only [o]
end
end Laurent725
#print axioms Laurent725.valid
