import WBits
import PExpr
import Mathlib.Tactic.Positivity
namespace Wide
open Finset PCode
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def ix (t : Atom) := t.x + 21*t.y + 441*t.z
def bucket (l : List Atom) (i : ℕ) := tot (fun t => if (ix t) = i then t.c else (0:ℤ)) l
theorem abs_bucket (l : List Atom) (i : ℕ) : (bucket l i).natAbs ≤ tot (fun t => t.c.natAbs) l := by
  unfold bucket
  induction l with
  | nil => simp [tot]
  | cons t ts ih =>
    rw [tot_cons,tot_cons]
    apply le_trans (Int.natAbs_add_le _ _)
    exact Nat.add_le_add (by split <;> simp) ih

theorem aggregate {R : Type} [CommRing R] (n : ℕ) (w : ℕ → R) (f : Atom → R)
    (l : List Atom) (h : ∀ t ∈ l, (ix t) < n ∧ f t = w (ix t) * t.c) :
    tot f l = ∑ i ∈ range n, w i * (bucket l i : R) := by
  induction l with
  | nil => simp [tot,bucket]
  | cons t l ih =>
    obtain ⟨hm,hf⟩ := h t List.mem_cons_self
    rw [tot_cons, ih (fun a ha => h a (List.mem_cons_of_mem t ha)),hf]
    have k (i : ℕ) :
        w i * (bucket (t::l) i : R) =
        (if (ix t) = i then w i * t.c else 0) + w i * (bucket l i : R) := by
      unfold bucket
      rw [tot_cons,Int.cast_add,mul_add]
      split <;> simp
    rw [sum_congr rfl (fun i _ => k i),sum_add_distrib]
    simp [mem_range.mpr hm]
theorem lane (t : Atom) : val (2^1024:ℤ) (2^21504) (2^451584) t = 2^(1024*(ix t))*t.c := by
  have d : 1024*(ix t) = 1024*t.x + 21504*t.y + 451584*t.z := by unfold ix;omega
  rw [PCode.val,d,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  ac_rfl
def inside (l : List Atom) := ∀ t ∈ l, t.x < 21 ∧ t.y < 21 ∧ t.z < 15
theorem pay_all {e : E} (h : Wide.ok e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [Wide.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dx,dy,dz,m⟩,valid⟩ := h
  have ins : inside (terms e) := by
    intro a ha
    exact ⟨lt_of_le_of_lt (deg_terms e 0 (by decide) a ha) dx,
      lt_of_le_of_lt (deg_terms e 1 (by decide) a ha) dy,
      lt_of_le_of_lt (deg_terms e 2 (by decide) a ha) dz⟩
  have lim (a : Atom) (ha : a ∈ terms e) : (ix a) < 8192 := by
    obtain ⟨h1,h2,h3⟩ := ins a ha
    unfold ix
    omega
  have b (i : ℕ) (_ : i < 8192) : (bucket (terms e) i).natAbs < 2^1023 :=
    lt_of_le_of_lt (abs_bucket (terms e) i) (by rwa [mass_terms])
  have de : evInt (2^1024) (2^21504) (2^451584) e = digits 8192 (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [digits,Int.cast_id] using aggregate (R:=ℤ) 8192
      (fun i => 2^(1024*i)) (val (2^1024) (2^21504) (2^451584)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := slots_nonnegative _ b valid
  let w : ℕ → ℝ := fun i => x^(i%21)*y^(i/21%21)*z^(i/441)
  have wv (a : Atom) (ha : a ∈ terms e) : (ix a) < 8192 ∧ val x y z a = w (ix a) * a.c := by
    refine ⟨lim a ha,?_⟩
    obtain ⟨i,j,k⟩ := ins a ha
    dsimp [PCode.val,w,ix]
    rw [show (a.x+21*a.y+441*a.z)%21 = a.x by omega,
        show (a.x+21*a.y+441*a.z)/21%21 = a.y by omega,
        show (a.x+21*a.y+441*a.z)/441 = a.z by omega]
    ac_rfl
  rw [ev_eq,aggregate 8192 w (val x y z) _ wv]
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (by unfold w;positivity) (by exact_mod_cast nonneg i (mem_range.mp hi))
end Wide
#print axioms Wide.pay_all
