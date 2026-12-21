import ECode
import WWeight
import PReal
namespace Elev
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1200
def sign (num : Nat) (p : Int) : Bool :=
  let m := Wide.mask num
  Nat.beq (Nat.land (Int.toNat (p + Int.ofNat m)) m) m
section
open Wide
theorem slots_nonnegative (num : Nat) (f : ℕ → ℤ)
    (small : ∀ i < (2^num), (f i).natAbs < 2^1023)
    (ok : Elev.sign num (digits (2^num) f) = true) (i : ℕ) (hi : i < (2^num)) : 0 ≤ f i := by
  let g := fun i => (f i + 2^1023).toNat
  let b := fun _ : ℕ => (2:ℕ)^1023
  have g0 (j : ℕ) (hj : j < (2^num)) : 0 ≤ f j + 2^1023 := by
    have := small j hj
    norm_num at this ⊢; omega
  have gb (j : ℕ) (hj : j < (2^num)) : g j < 2^1024 := by
    have := small j hj
    dsimp [g]
    norm_num at this ⊢; omega
  have me : Wide.mask num = stream (2^num) b := mask_eq num
  have hpack : digits (2^num) f + (↑(Wide.mask num) : ℤ) = ↑(stream (2^num) g) := by
    rw [me]
    unfold digits stream
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have gc : (g j : ℤ) = f j + 2^1023 := Int.toNat_of_nonneg (g0 _ (mem_range.mp hj))
    rw [gc]
    change 2^(1024*j)*f j + 2^(1024*j)*((↑(2^1023:ℕ)):ℤ) = 2^(1024*j)*(f j+2^1023)
    rw [Int.natCast_pow,show (↑(2:ℕ):ℤ) = 2 by rfl]
    ring
  unfold Elev.sign at ok
  have h := Nat.eq_of_beq_eq_true ok
  change (digits (2^num) f + (↑(Wide.mask num):ℤ)).toNat &&& Wide.mask num = Wide.mask num at h
  rw [hpack,Int.toNat_natCast,me] at h
  have a := congrArg (fun x : ℕ => x.testBit (1024*i+1023)) h
  change ((stream (2^num) g) &&& (stream (2^num) b)).testBit (1024*i+1023) = (stream (2^num) b).testBit (1024*i+1023) at a
  rw [Nat.testBit_and,stream_bit _ _ gb i hi,stream_bit _ b (by intros;exact (by decide : (2:ℕ)^1023 < 2^1024)) i hi] at a
  by_contra ht
  have hlt : g i < 2^1023 := by dsimp [g];norm_num;omega
  rw [Nat.testBit_lt_two_pow hlt] at a
  change (false && (2^1023:ℕ).testBit 1023) = (2^1023:ℕ).testBit 1023 at a
  simp only [Nat.testBit_two_pow,decide_true, Bool.false_and, Bool.false_eq_true] at a
end
open PCode
namespace Level0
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
def inside (l : List Atom) := ∀ t ∈ l, t.x < 21 ∧ t.y < 21 ∧ t.z < 18
theorem pay_all {e : E} (h : Elev.test 21 18 13 e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [Elev.test,Bool.and_eq_true,decide_eq_true_eq] at h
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
  have de : evInt (2^1024) (2^21504) (2^451584) e = Wide.digits 8192 (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [Wide.digits,Int.cast_id] using aggregate (R:=ℤ) 8192
      (fun i => 2^(1024*i)) (val (2^1024) (2^21504) (2^451584)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := Elev.slots_nonnegative 13 _ b valid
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
end Level0
namespace Level1
def ix (t : Atom) := t.x + 23*t.y + 529*t.z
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
theorem lane (t : Atom) : val (2^1024:ℤ) (2^23552) (2^541696) t = 2^(1024*(ix t))*t.c := by
  have d : 1024*(ix t) = 1024*t.x + 23552*t.y + 541696*t.z := by unfold ix;omega
  rw [PCode.val,d,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  ac_rfl
def inside (l : List Atom) := ∀ t ∈ l, t.x < 23 ∧ t.y < 23 ∧ t.z < 15
theorem pay_all {e : E} (h : Elev.test 23 15 13 e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [Elev.test,Bool.and_eq_true,decide_eq_true_eq] at h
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
  have de : evInt (2^1024) (2^23552) (2^541696) e = Wide.digits 8192 (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [Wide.digits,Int.cast_id] using aggregate (R:=ℤ) 8192
      (fun i => 2^(1024*i)) (val (2^1024) (2^23552) (2^541696)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := Elev.slots_nonnegative 13 _ b valid
  let w : ℕ → ℝ := fun i => x^(i%23)*y^(i/23%23)*z^(i/529)
  have wv (a : Atom) (ha : a ∈ terms e) : (ix a) < 8192 ∧ val x y z a = w (ix a) * a.c := by
    refine ⟨lim a ha,?_⟩
    obtain ⟨i,j,k⟩ := ins a ha
    dsimp [PCode.val,w,ix]
    rw [show (a.x+23*a.y+529*a.z)%23 = a.x by omega,
        show (a.x+23*a.y+529*a.z)/23%23 = a.y by omega,
        show (a.x+23*a.y+529*a.z)/529 = a.z by omega]
    ac_rfl
  rw [ev_eq,aggregate 8192 w (val x y z) _ wv]
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (by unfold w;positivity) (by exact_mod_cast nonneg i (mem_range.mp hi))
end Level1
namespace Level2
def ix (t : Atom) := t.x + 25*t.y + 625*t.z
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
theorem lane (t : Atom) : val (2^1024:ℤ) (2^25600) (2^640000) t = 2^(1024*(ix t))*t.c := by
  have d : 1024*(ix t) = 1024*t.x + 25600*t.y + 640000*t.z := by unfold ix;omega
  rw [PCode.val,d,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  ac_rfl
def inside (l : List Atom) := ∀ t ∈ l, t.x < 25 ∧ t.y < 25 ∧ t.z < 21
theorem pay_all {e : E} (h : Elev.test 25 21 14 e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [Elev.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dx,dy,dz,m⟩,valid⟩ := h
  have ins : inside (terms e) := by
    intro a ha
    exact ⟨lt_of_le_of_lt (deg_terms e 0 (by decide) a ha) dx,
      lt_of_le_of_lt (deg_terms e 1 (by decide) a ha) dy,
      lt_of_le_of_lt (deg_terms e 2 (by decide) a ha) dz⟩
  have lim (a : Atom) (ha : a ∈ terms e) : (ix a) < (2^14) := by
    obtain ⟨h1,h2,h3⟩ := ins a ha
    unfold ix
    omega
  have b (i : ℕ) (_ : i < (2^14)) : (bucket (terms e) i).natAbs < 2^1023 :=
    lt_of_le_of_lt (abs_bucket (terms e) i) (by rwa [mass_terms])
  have de : evInt (2^1024) (2^25600) (2^640000) e = Wide.digits (2^14) (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [Wide.digits,Int.cast_id] using aggregate (R:=ℤ) (2^14)
      (fun i => 2^(1024*i)) (val (2^1024) (2^25600) (2^640000)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := Elev.slots_nonnegative 14 _ b valid
  let w : ℕ → ℝ := fun i => x^(i%25)*y^(i/25%25)*z^(i/625)
  have wv (a : Atom) (ha : a ∈ terms e) : (ix a) < (2^14) ∧ val x y z a = w (ix a) * a.c := by
    refine ⟨lim a ha,?_⟩
    obtain ⟨i,j,k⟩ := ins a ha
    dsimp [PCode.val,w,ix]
    rw [show (a.x+25*a.y+625*a.z)%25 = a.x by omega,
        show (a.x+25*a.y+625*a.z)/25%25 = a.y by omega,
        show (a.x+25*a.y+625*a.z)/625 = a.z by omega]
    ac_rfl
  rw [ev_eq,aggregate (2^14) w (val x y z) _ wv]
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (by unfold w;positivity) (by exact_mod_cast nonneg i (mem_range.mp hi))
end Level2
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
theorem lane (t : Atom) : val (2^1024:ℤ) (2^31744) (2^984064) t = 2^(1024*(ix t))*t.c := by
  have d : 1024*(ix t) = 1024*t.x + 31744*t.y + 984064*t.z := by unfold ix;omega
  rw [PCode.val,d,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  ac_rfl
def inside (l : List Atom) := ∀ t ∈ l, t.x < 31 ∧ t.y < 31 ∧ t.z < 27
theorem pay_all {e : E} (h : Elev.test 31 27 15 e = true)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ ev x y z e := by
  rw [Elev.test,Bool.and_eq_true,decide_eq_true_eq] at h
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
  have b (i : ℕ) (_ : i < (2^15)) : (bucket (terms e) i).natAbs < 2^1023 :=
    lt_of_le_of_lt (abs_bucket (terms e) i) (by rwa [mass_terms])
  have de : evInt (2^1024) (2^31744) (2^984064) e = Wide.digits (2^15) (bucket (terms e)) := by
    rw [ev_z,ev_eq]
    simpa only [Wide.digits,Int.cast_id] using aggregate (R:=ℤ) (2^15)
      (fun i => 2^(1024*i)) (val (2^1024) (2^31744) (2^984064)) (terms e)
      (fun a ha => ⟨lim a ha, by rw [Int.cast_id]; exact lane a⟩)
  rw [de] at valid
  have nonneg := Elev.slots_nonnegative 15 _ b valid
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

theorem descended {i j k : ℝ} {a b : Nat} {e : E}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (h : 0 ≤ ev i j k (lift e a b)) :
    0 ≤ ev i j k e := by
  simp only [lift,ev,ev_pow,one,Int.cast_one] at h
  exact nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left h (by positivity)) (by positivity)) (by positivity)
theorem sufficient {mode : Mode} {e : E} (h : higher e mode = true)
    (i j k : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) : 0 ≤ ev i j k e := by
  cases mode
  · exact descended hi hj hk (Level0.pay_all (e:=lift e 0 3) h i j k hi hj hk)
  · exact descended hi hj hk (Level1.pay_all (e:=lift e 2 0) h i j k hi hj hk)
  · exact descended hi hj hk (Level2.pay_all (e:=lift e 4 6) h i j k hi hj hk)
  · exact descended hi hj hk (Level3.pay_all (e:=lift e 10 12) h i j k hi hj hk)
end Elev
#print axioms Elev.sufficient
