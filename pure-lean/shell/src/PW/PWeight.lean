import PBits
import PExpr
import Mathlib.Tactic.Positivity
open Finset
namespace PCode
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def bucket (l : List Atom) (i : ℕ) := tot (fun t => if t.ix = i then t.c else (0:ℤ)) l
theorem abs_bucket (l : List Atom) (i : ℕ) : (bucket l i).natAbs ≤ tot (fun t => t.c.natAbs) l := by
  unfold bucket
  induction l with
  | nil => simp [tot]
  | cons t ts ih =>
    rw [tot_cons,tot_cons]
    apply le_trans (Int.natAbs_add_le _ _)
    exact Nat.add_le_add (by split <;> simp) ih

theorem aggregate {R : Type} [CommRing R] (n : ℕ) (w : ℕ → R) (f : Atom → R)
    (l : List Atom) (h : ∀ t ∈ l, t.ix < n ∧ f t = w t.ix * t.c) :
    tot f l = ∑ i ∈ range n, w i * (bucket l i : R) := by
  induction l with
  | nil => simp [tot,bucket]
  | cons t l ih =>
    obtain ⟨hm,hf⟩ := h t List.mem_cons_self
    rw [tot_cons, ih (fun a ha => h a (List.mem_cons_of_mem t ha)),hf]
    have k (i : ℕ) :
        w i * (bucket (t::l) i : R) =
        (if t.ix = i then w i * t.c else 0) + w i * (bucket l i : R) := by
      unfold bucket
      rw [tot_cons,Int.cast_add,mul_add]
      split <;> simp
    rw [sum_congr rfl (fun i _ => k i),sum_add_distrib]
    simp [mem_range.mpr hm]
theorem lane (t : Atom) : val (2^640:ℤ) (2^10240) (2^163840) t = 2^(640*t.ix)*t.c := by
  have d : 640*t.ix = 640*t.x + 10240*t.y + 163840*t.z := by unfold Atom.ix;omega
  rw [val,d,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  ac_rfl
def inside (l : List Atom) := ∀ t ∈ l, t.x < 16 ∧ t.y < 16 ∧ t.z < 16
theorem pay_all {e : E} (h : ok e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dx,dy,dz,m⟩,valid⟩ := h
  have ins : inside (terms e) := by
    intro a ha
    exact ⟨lt_of_le_of_lt (deg_terms e 0 (by decide) a ha) dx,
      lt_of_le_of_lt (deg_terms e 1 (by decide) a ha) dy,
      lt_of_le_of_lt (deg_terms e 2 (by decide) a ha) dz⟩
  have lim (a : Atom) (ha : a ∈ terms e) : a.ix < 4096 := by
    obtain ⟨h1,h2,h3⟩ := ins a ha
    unfold Atom.ix
    omega
  have b (i : ℕ) (_ : i < 4096) : (bucket (terms e) i).natAbs < 2^639 :=
    lt_of_le_of_lt (abs_bucket (terms e) i) (by rwa [mass_terms])
  have de : evInt (2^640) (2^10240) (2^163840) e = digits 4096 (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [digits,Int.cast_id] using aggregate (R:=ℤ) 4096
      (fun i => 2^(640*i)) (val (2^640) (2^10240) (2^163840)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := slots_nonnegative _ b valid
  let w : ℕ → ℝ := fun i => x^(i%16)*y^(i/16%16)*z^(i/256)
  have wv (a : Atom) (ha : a ∈ terms e) : a.ix < 4096 ∧ val x y z a = w a.ix * a.c := by
    refine ⟨lim a ha,?_⟩
    obtain ⟨i,j,k⟩ := ins a ha
    dsimp [val,w,Atom.ix]
    rw [show (a.x+16*a.y+256*a.z)%16 = a.x by omega,
        show (a.x+16*a.y+256*a.z)/16%16 = a.y by omega,
        show (a.x+16*a.y+256*a.z)/256 = a.z by omega]
    ac_rfl
  rw [ev_eq,aggregate 4096 w (val x y z) _ wv]
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (by unfold w;positivity) (by exact_mod_cast nonneg i (mem_range.mp hi))
end PCode
#print axioms PCode.pay_all
