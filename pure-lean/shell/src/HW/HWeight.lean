import HBits
import PReal
namespace Deep
open Finset PCode
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
namespace Level3
def ix (t : Atom) := t.x + 31*t.y + 961*t.z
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
theorem lane (t : Atom) : val (2^1088:ℤ) (2^33728) (2^1045568) t = 2^(1088*(ix t))*t.c := by
  have d : 1088*(ix t) = 1088*t.x + 33728*t.y + 1045568*t.z := by unfold ix;omega
  rw [PCode.val,d,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  ac_rfl
def inside (l : List Atom) := ∀ t ∈ l, t.x < 31 ∧ t.y < 31 ∧ t.z < 27
theorem pay_all {e : E} (h : Deep.test 31 27 15 e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [Deep.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dx,dy,dz,m⟩,valid⟩ := h
  have ins : inside (terms e) := by
    intro a ha
    exact ⟨lt_of_le_of_lt (deg_terms e 0 (by decide) a ha) dx,
      lt_of_le_of_lt (deg_terms e 1 (by decide) a ha) dy,
      lt_of_le_of_lt (deg_terms e 2 (by decide) a ha) dz⟩
  have lim (a : Atom) (ha : a ∈ terms e) : (ix a) < (2^15) := by
    obtain ⟨h1,h2,h3⟩ := ins a ha
    unfold ix
    omega
  have b (i : ℕ) (_ : i < (2^15)) : (bucket (terms e) i).natAbs < 2^1087 :=
    lt_of_le_of_lt (abs_bucket (terms e) i) (by rwa [mass_terms])
  have de : evInt (2^1088) (2^33728) (2^1045568) e = Deep.digits (2^15) (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [Deep.digits,Int.cast_id] using aggregate (R:=ℤ) (2^15)
      (fun i => 2^(1088*i)) (val (2^1088) (2^33728) (2^1045568)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := Deep.slots_nonnegative _ b valid
  let w : ℕ → ℝ := fun i => x^(i%31)*y^(i/31%31)*z^(i/961)
  have wv (a : Atom) (ha : a ∈ terms e) : (ix a) < (2^15) ∧ val x y z a = w (ix a) * a.c := by
    refine ⟨lim a ha,?_⟩
    obtain ⟨i,j,k⟩ := ins a ha
    dsimp [PCode.val,w,ix]
    rw [show (a.x+31*a.y+961*a.z)%31 = a.x by omega,
        show (a.x+31*a.y+961*a.z)/31%31 = a.y by omega,
        show (a.x+31*a.y+961*a.z)/961 = a.z by omega]
    ac_rfl
  rw [ev_eq,aggregate (2^15) w (val x y z) _ wv]
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (by unfold w;positivity) (by exact_mod_cast nonneg i (mem_range.mp hi))
end Level3


theorem sufficient {e : E} (h : higher e .m3 = true)
    (i j k : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) : 0 ≤ ev i j k e := by
  have a := Level3.pay_all (e:=lift e 10 12) h i j k hi hj hk
  simp only [lift,ev,ev_pow,one,Int.cast_one] at a
  exact nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left a (by positivity)) (by positivity)) (by positivity)
end Deep
#print axioms Deep.sufficient
