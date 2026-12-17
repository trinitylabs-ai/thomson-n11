import BatchPrismPrice
import BatchParity
import PrismCutKeys
import Mathlib.Data.Int.ModEq
import PrismBill
import PrismColumn
import BatchPairPanels
import PrismDigit

-- PrismAverage
namespace Thomson.Prism.Route
open Finset Thomson.EarlyJet Thomson.EarlyJet.Price74 Thomson.EarlyJet.Solo
open Thomson.DelaunayHandoff.ShellPhysical
open Thomson.Frame33
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

theorem chars : ∀ s j, χ s (Fin.succ (n:=19) j) =
    Parity.delta s (Parity.change.parity j) := by decide +kernel

def dil (a : ℝ) (x : Dir) : Dir := fun j => a * x j
theorem select (a : ℝ) (x : Dir) (s : Fin 4) :
    alt s (pluck (dil a x)) = pluck (dil a (Parity.sign Parity.change s x)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have h : χ s 0 = 1 := by
      simp [χ,bits, fst, snd]
    rw [alt,h,pluck0,pluck0,Int.cast_one,one_mul]
  · rw [alt,chars,pluckS,pluckS,dil,dil,Parity.sign]
    ring

theorem radial_dil {x : Dir} (hx : lengthSq x = 1) (a : ℝ) :
    evl (pluck (dil a x)) radial = a^2 := by
  unfold lengthSq at hx
  simp only [radial_eval,pluckS,dil,mul_pow,← mul_sum,hx,mul_one]

theorem unit_bound {x : Dir} (hx : lengthSq x = 1) {a : ℝ} (ha : a^2 ≤ 1) :
    ∀ j, |pluck (dil a x) j| ≤ 1 := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · rw [pluckS]
    apply abs_le.mpr
    have H : (dil a x i)^2 ≤ 1 := by
      have hr := (radial_dil hx a).trans_le ha
      simp only [radial_eval,pluckS] at hr
      exact le_trans (single_le_sum (f:= fun k => (dil a x k)^2) (fun k _ => sq_nonneg _)
        (mem_univ i)) hr
    constructor <;> nlinarith [sq_nonneg (dil a x i - 1), sq_nonneg (dil a x i + 1)]

theorem outcome {d : Fin 55 → Local} {b : Bars}
    (h : ∀ x : Letter → ℝ, x 0 = 1 → (∀ i, |x i| ≤ 1) → |evl x (discrepancy d b)| ≤ (toll:ℝ))
    (hs : ∀ (x : Dir) (a : ℝ), c d (dil a x) = amp (c d x) a)
    (r : ℝ) (x : Dir) (hr : 11/50 ≤ r) (ht : r ≤ 8/25) (hx : lengthSq x = 1) :
    4*(139/10^6) < r^2 * ∑ s, Blossom.normalized (c d (Parity.sign Parity.change s x)) r := by
  let a := r / (8/25)
  have hu : a^2 ≤ 1 := pow_le_one₀ (by dsimp [a]; linarith) ((div_le_one (by norm_num)).mpr ht)
  have hl : (11/16:ℝ)^2 ≤ a^2 :=
    pow_le_pow_left₀ (by norm_num) (by dsimp [a]; linarith) _
  have hh := price_general hl hu (h _ (pluck0 _) (unit_bound hx hu))
    (fun s => dil a (Parity.sign Parity.change s x)) (select a x)
    (fun s => radial_dil ((Parity.normsign _ s x).trans hx) a)
  have he (s : Fin 4) : (8/25:ℝ)^2 *
      Blossom.normalized (c d (dil a (Parity.sign Parity.change s x))) (8/25) =
      r^2 * Blossom.normalized (c d (Parity.sign Parity.change s x)) r := by
    rw [hs]
    exact Solo.convert (by norm_num)
  rw [mul_sum]
  simp_rw [← he]
  rw [← mul_sum]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hh (by norm_num))
  have hm := plenty (by norm_num : (0:ℝ) < 11/50) hr ht (by norm_num : (0:ℝ) ≤ 139/10^6)
  unfold a
  linarith only [hm]

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.outcome

-- PrismCutSound
namespace Thomson.Prism.Route.Fold
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 1800000

def actual (a : Fin 4 → ℤ) (l : Lane) := (l.map a).prod
def coefficient (a : Fin 4 → ℤ) (t : Term) : ℤ :=
  t.q * relative t.deg * actual a (letters t)
theorem actual_eval (a : Fin 4 → ℤ) (t : Term) :
    actual a (letters t) = a 0 ^ t.a * a 1 ^ t.b * a 2 ^ t.c * a 3 ^ t.d := by
  simp [actual,letters,List.map_replicate,mul_assoc]

theorem compress (a : Fin 4 → ℤ) (w : Lane) :
    val a w ≡ actual a w [ZMOD modulus] := by
  induction w with
  | nil => exact Int.ModEq.refl _
  | cons i w ih =>
    cases w with
    | nil => simp [val,actual]
    | cons j w =>
      change (a i * val a (j::w)) % modulus ≡ a i * actual a (j::w) [ZMOD modulus]
      exact Int.ModEq.trans (Int.emod_emod _ _) (ih.mul_left _)

theorem bucket_mod (a : Fin 4 → ℤ) (b : Lane) (ts : List Term) :
    val a b * ((bucket b ts).map (fun t => t.2*val a t.1)).sum ≡
    (ts.map fun t => if (letters t).take 3 = b then coefficient a t else 0).sum [ZMOD modulus] := by
  induction ts with
  | nil => simp [bucket]
  | cons t ts ih =>
    unfold bucket at *
    rw [List.filter_cons,List.map_cons (f:=fun t => if (letters t).take 3 = b then coefficient a t else 0),
        List.sum_cons]
    by_cases h : (letters t).take 3 = b
    · subst b
      simp only [beq_self_eq_true,if_true,List.map_cons,List.sum_cons,mul_add,rhs]
      refine Int.ModEq.add ?_ ih
      have h1 := (compress a ((letters t).take 3)).mul ((compress a ((letters t).drop 3)).mul_left
        (t.q * relative t.deg))
      refine h1.trans (congrArg (fun j : ℤ => j % modulus) ?_)
      have h2 : actual a ((letters t).take 3) * actual a ((letters t).drop 3) =
          actual a (letters t) := by
        unfold actual
        rw [← List.prod_append,← List.map_append,List.take_append_drop]
      rw [coefficient,← h2]
      ring
    · simp only [beq_iff_eq,h,if_false,zero_add]
      exact ih

def hitSum (ts : List Term) (a : Fin 4 → ℤ) (b : Lane) :=
  (ts.map fun t => if (letters t).take 3 = b then coefficient a t else 0).sum
theorem sum_one (a : Fin 4 → ℤ) (b : Lane) (ts : List Term) :
    one a b (bucket b ts) ≡ hitSum ts a b [ZMOD modulus] := by
  exact Int.ModEq.trans (Int.emod_emod _ _) (bucket_mod a b ts)

theorem sum_all (a : Fin 4 → ℤ) (ts : List Term) (bs : List Lane) :
    bill a ts bs ≡ (bs.map (hitSum ts a)).sum [ZMOD modulus] := by
  induction bs with
  | nil => exact Int.ModEq.refl _
  | cons b l ih => exact (sum_one a b ts).add ih

theorem count_once (a : Fin 4 → ℤ) (ts : List Term) (bs : List Lane) (hn : bs.Nodup)
    (hm : ∀ t ∈ ts, (letters t).take 3 ∈ bs) :
    (bs.map (hitSum ts a)).sum = (ts.map (coefficient a)).sum := by
  induction ts with
  | nil =>
    have z : hitSum [] a = fun _ => 0 := by funext b; simp [hitSum]
    simp [z]
  | cons t ts ih =>
    have hs : hitSum (t::ts) a = fun b =>
        (if (letters t).take 3 = b then coefficient a t else 0) + hitSum ts a b := by
      funext b; simp [hitSum]
    rw [hs,List.sum_map_add,ih (fun v hv => hm v (List.mem_cons_of_mem t hv)),List.map_cons,List.sum_cons]
    congr 1
    let f : Lane → ℤ := fun b => if (letters t).take 3 = b then coefficient a t else 0
    have ht := hm t List.mem_cons_self
    have hperm := (List.perm_cons_erase ht).map f
    change (bs.map f).sum = _
    rw [hperm.sum_eq,List.map_cons,List.sum_cons]
    have he : ∀ j ∈ bs.erase ((letters t).take 3), f j = 0 := by
      intro j hj
      have h : (letters t).take 3 ≠ j := fun e => hn.not_mem_erase (e.symm ▸ hj)
      exact if_neg h
    have h0 : ((bs.erase ((letters t).take 3)).map f).sum = 0 := by
      apply List.sum_eq_zero
      intro j hj
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
      exact he z hz
    rw [h0,add_zero]; simp [f]

theorem evaluated (a : Fin 4 → ℤ) (ts : List Term) :
    bill a ts (keys ts) ≡ (ts.map (coefficient a)).sum [ZMOD modulus] := by
  rw [← count_once a ts (keys ts) (distinct ts)
    (fun t ht => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩))]
  exact sum_all a ts _
end
end Thomson.Prism.Route.Fold
#print axioms Thomson.Prism.Route.Fold.evaluated

-- PrismValue
namespace Thomson.Prism.Route.Fold
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 2100000

def huge : ℤ := ((2^384:ℕ):ℤ)
theorem coord_ok (i : I) (s : Fin 4) (p : Local) (j : Fin 4) :
    coord i s p j = evl (alt s (scalar frozen i huge)) (linear p j) := by
  rw [linear_eval,coord,List.finRange,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Int.shiftLeft_eq,Function.comp_apply,Fin.val_succ,huge,alt,χ,scalar,bits,signed,
    Int.cast_id,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]

theorem offer_ok (i : I) (s : Fin 4) (p : Local) (t : Term) :
    evl (alt s (scalar frozen i huge)) (offer p t) =
    if allowed t then coefficient (coord i s p) t else 0 := by
  rw [offer]
  by_cases h : 2 ≤ t.deg ∧ t.deg ≤ 6
  · simp only [h.1,h.2,and_self,if_true,scalar_ev,Int.cast_id,monomial_eval,allowed,decide_true,
      coefficient,actual_eval,coord_ok]
  · simp [h,evl,weigh,allowed]

theorem row_billed (i : I) (s : Fin 4) (p : Local) (ts : List Term) :
    evl (alt s (scalar frozen i huge)) (sumP (offer p) ts) =
      ((ts.filter allowed).map (coefficient (coord i s p))).sum := by
  rw [sumP_eval]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,offer_ok,ih,List.filter_cons]
    cases allowed t <;> simp

theorem projected (i : I) (s : Fin 4) (p : Local) :
    bill (coord i s p) (p.terms.filter allowed) (keys (p.terms.filter allowed))
      ≡ evl (alt s (scalar frozen i huge)) (sumP (offer p) p.terms) [ZMOD modulus] := by
  rw [row_billed]
  exact evaluated _ _

theorem chunks (a : Fin 4 → ℤ) (ts : List Term) (l r : List Lane) :
    bill a ts (l++r) = bill a ts l + bill a ts r := by
  simp only [bill,List.map_append,List.sum_append]

theorem take_add (l : List Lane) (n m : ℕ) :
    l.take (n+m) = l.take n ++ (l.drop n).take m := by
  induction n generalizing l with
  | zero => simp
  | succ n ih => cases l <;> simp [Nat.succ_add,ih]

theorem addChunks (i : I) (s : Fin 4) (p : Local) (n m : ℕ) :
    evaluate i s p 0 (n+m) = evaluate i s p 0 n + evaluate i s p n m := by
  unfold evaluate
  simp only [List.drop_zero,take_add,chunks]

theorem finish {i : I} {s : Fin 4} {p : Local} {n : ℕ} {t : ℤ}
    (hn : (keys (p.terms.filter allowed)).length ≤ n)
    (h : evaluate i s p 0 n ≡ t [ZMOD modulus]) :
    evl (alt s (scalar frozen i huge)) (sumP (offer p) p.terms) ≡ t [ZMOD modulus] := by
  apply (projected i s p).symm.trans
  unfold evaluate at h
  simpa only [List.drop_zero,List.take_of_length_le hn] using h

end
end Thomson.Prism.Route.Fold
#print axioms Thomson.Prism.Route.Fold.finish

-- PrismDegree
namespace Thomson.Prism.Route
open Thomson.EarlyJet.Price74
noncomputable section
set_option maxHeartbeats 2100000

theorem deg_weaken {l : Poly} {n m : ℕ} (h : degree l n) (hn : n ≤ m) : degree l m :=
  fun t ht => (h t ht).trans hn
theorem deg_all {α : Type} {d : ℕ} {f : α → Poly} {l : List α}
    (h : ∀ j ∈ l, degree (f j) d) : degree (sumP f l) d := by
  intro t ht
  obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp ht
  exact h j hj t hk
theorem deg_var (j : Fin 19) : degree (variableAt j) 1 := by
  simp [degree,variableAt]
theorem deg_linear (p : Local) (i : Fin 4) : degree (linear p i) 1 :=
  deg_all fun j _ => deg_scale _ (deg_var j)
theorem deg_offer (p : Local) (t : Term) : degree (offer p t) 6 := by
  rw [offer]
  split
  next h =>
    refine deg_scale _ (deg_weaken ?_ h.2)
    exact deg_mul (deg_mul (deg_mul (deg_pw (deg_linear p 0) t.a)
       (deg_pw (deg_linear p 1) t.b)) (deg_pw (deg_linear p 2) t.c))
       (deg_pw (deg_linear p 3) t.d)
  next => simp [degree]
theorem deg_radial : degree radial 2 := deg_all fun j _ => deg_pw (deg_var j) 2

theorem whole_degree {data : Fin 55 → Local} {bars : Bars}
    (h : degree (lift bars) 6) : okay (discrepancy data bars) := by
  apply good_part
  exact deg_plus (deg_plus (deg_all fun n _ => deg_all fun t _ => deg_offer (data n) t)
      (deg_plus (deg_scale _ (deg_weaken deg_radial (by decide)))
        (deg_scale _ (deg_weaken (deg_mul deg_radial deg_radial) (by decide))))) (deg_scale _ h)
theorem plus_size {α : Type} (f : α → Poly) (l : List α) :
    size (sumP f l) = (l.map fun j => size (f j)).sum := by
  unfold sumP
  induction l with
  | nil => simp [size]
  | cons a t ih => rw [List.flatMap_cons,size_plus,ih,List.map_cons,List.sum_cons]

theorem var_size (j : Fin 19) : size (variableAt j) = 1 := rfl
theorem lin_size (p : Local) (i : Fin 4) : size (linear p i) = tally p i := by
  simp only [linear,plus_size,amplify,size_shift,var_size,Nat.mul_one,tally]
theorem offer_size (p : Local) (t : Term) : size (offer p t) = priceSize p t := by
  rw [offer,priceSize]
  split
  · simp only [amplify,size_shift,monomial,size_mul,size_pw,lin_size]
  · rfl

theorem mass (data : Fin 55 → Local) : size (totalP data) = bigBill data := by
  simp only [totalP,plus_size,offer_size,bigBill,bill]
theorem weight_radial : size radial = 19 := by
  simp only [radial,plus_size,size_pw,var_size]
  decide +kernel

theorem small {b : Bars} (h : size (lift b) ≤ 2^165) :
    2*size (discrepancy all b) < 2^384 := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (size_part _))
  simp only [budget,size_plus,amplify,size_shift,size_mul,mass,weight_radial]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_right charge_limit _) (Nat.mul_le_mul_left _ h)))
      (of_decide_eq_true joint_limit)

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.small

-- PrismBar
namespace Thomson.Prism.Route
open Thomson.Radix Finset
noncomputable section
set_option maxHeartbeats 2000000

def bar (m : Basis) (x : ℕ) := (List.range m.n).map fun i =>
  (key m i, Panel.read 64 58 x i)
def safeColumn (short : Bool) (p : Poly) : Prop :=
  degree p (if short then 2 else 3) ∧ size p ≤ 2^67 ∧
  ∀ (s : Fin 4) (x : Letter → ℤ), evl (alt s x) p ^ 2 = evl x p ^ 2

theorem subsize {m : Basis} {x : ℕ} (h : under m x = true)
    (l : List ℕ) (hl : ∀ i ∈ l, i < m.n) :
    size (l.map fun i => (key m i, Panel.read 64 58 x i)) ≤ 2^58 * l.length := by
  induction l with
  | nil => simp [size]
  | cons i l ih =>
    rw [List.map_cons,size,List.length_cons,Nat.mul_succ,Nat.add_comm]
    apply Nat.add_le_add (ih fun j hj => hl j (List.mem_cons_of_mem i hj))
    have ht : Panel.fits 64 58 m.n x = true := by
      simpa only [under,Cycle.narrow,Cycle.rep_eq (show 0 < 64 by decide)] using h
    have hb := Panel.read_bound (by decide : 58 < 64) ht (hl i List.mem_cons_self)
    rw [abs_le] at hb
    omega

theorem key_d (m : Basis) (i : ℕ) : (key m i).length ≤ 3 := by
  unfold key
  dsimp only
  split <;> simp

theorem bit_prod (s : Fin 4) (i j : ℕ) :
    (-1:ℤ)^bits s i j = (-1:ℤ)^bits s (i%2) (j%2) := by
  simp only [bits,pow_add,mul_comm (s.val%2),mul_comm (s.val/2),pow_mul]
  rw [← parity i,← parity j]

theorem a_bar (s : Fin 4) (x : Letter → ℤ) (m : Basis) (z : ℕ)
    (l : List ℕ) (h : ∀ i ∈ l, homogeneous m i = true) :
    evl (alt s x) (l.map fun i => (key m i,Panel.read 64 58 z i)) =
    (-1:ℤ)^bits s m.parity₁ m.parity₂ * evl x (l.map fun i => (key m i,Panel.read 64 58 z i)) := by
  induction l with
  | nil => simp [evl,weigh]
  | cons i l ih =>
    have hh := h i List.mem_cons_self
    rw [homogeneous,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hh
    have hi := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    unfold evl at *
    rw [List.map_cons,weigh,weigh,hi,weighted,bit_prod,hh.1,hh.2]
    ring

theorem bar_safe {m : Basis} {b : Bool} (ht : test m b = true)
    {z : ℕ} (hz : under m z = true) : safeColumn b (bar m z) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  refine ⟨?_,?_,?_⟩
  · intro t ht'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht'
    cases b with
    | false => exact key_d m i
    | true =>
      have hh := (ht.2 i hi).2
      simpa [slim] using hh
  · exact le_trans (subsize hz _ (fun i hi => List.mem_range.mp hi)) (by
      rw [List.length_range]
      exact (Nat.mul_le_mul_left _ ht.1).trans (by decide))
  · intro s x
    rw [bar,a_bar s x m z _ (fun i hi => (ht.2 i hi).1),mul_pow,← pow_mul,Nat.mul_comm (bits _ _ _) 2,
        pow_mul,show (-1:ℤ)^2=1 by norm_num,one_pow,one_mul]

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.bar_safe

-- PrismStable
namespace Thomson.Prism.Route
noncomputable section
set_option maxHeartbeats 1500000

def group (b : Bool) (l : List Poly) := ∀ p ∈ l, safeColumn b p
def Stable (B : Bars) : Prop :=
  group false B.cubic ∧ group true B.quadratic ∧
  B.cubic.length ≤ 1600 ∧ B.quadratic.length ≤ 220

theorem group.join {b : Bool} {l r : List Poly} (hl : group b l) (hr : group b r) :
    group b (l++r) := fun p hp => (List.mem_append.mp hp).elim (hl p) (hr p)
theorem onGroup {m : Basis} {b : Bool} (h : test m b = true)
    {xs : List ℕ} (hx : xs.all (under m) = true) :
    group b (xs.map (bar m)) := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact bar_safe h (List.all_eq_true.mp hx j hj)

theorem group.mass {b : Bool} {l : List Poly} (h : group b l) :
    size (sqsum l) ≤ l.length * 2^134 := by
  induction l with
  | nil => simp [sqsum,sumP,size]
  | cons x l ih =>
    have hx := (h x List.mem_cons_self).2.1
    have hy := ih fun p hp => h p (List.mem_cons_of_mem x hp)
    change size (mul x x ++ sqsum l) ≤ _
    rw [size_plus,size_mul,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add hy ((Nat.mul_le_mul hx hx).trans (by decide))

theorem group.bound {b : Bool} {l : List Poly} (h : group b l) :
    degree (sqsum l) ((if b then 2 else 3)+(if b then 2 else 3)) :=
  deg_all fun p hp => deg_mul (h p hp).1 (h p hp).1

theorem Stable.shape {z : Bars} (h : Stable z) :
    degree (lift z) 6 ∧ size (lift z) ≤ 2^165 := by
  have hc : degree (sqsum z.cubic) 6 := group.bound h.1
  have hq : degree (sqsum z.quadratic) 4 := group.bound h.2.1
  refine ⟨deg_plus (deg_plus hc (deg_weaken hq (by decide)))
      (deg_scale _ (deg_mul deg_radial hq)),?_⟩
  have u := (group.mass h.1).trans (Nat.mul_le_mul_right _ h.2.2.1)
  have v := (group.mass h.2.1).trans (Nat.mul_le_mul_right _ h.2.2.2)
  simp only [lift,size_plus,amplify,size_shift,size_mul,weight_radial]
  exact (Nat.add_le_add (Nat.add_le_add u v)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v))).trans (by decide)

theorem group.sign {b : Bool} {l : List Poly} (h : group b l) (s : Fin 4)
    (x : Letter → ℤ) : evl (alt s x) (sqsum l) = evl x (sqsum l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 := (h p List.mem_cons_self).2.2 s x
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    change evl _ (mul p p ++ sqsum l) = evl _ (mul p p ++ sqsum l)
    rw [plus,plus,times_ev,times_ev,← pow_two,← pow_two,h1,h2]

theorem radial_fixed (s : Fin 4) (x : Letter → ℤ) :
    evl (alt s x) radial = evl x radial := by
  simp only [radial_eval,alt,χ,mul_pow,Int.cast_id]
  apply Finset.sum_congr rfl
  intro j _
  have h (i : ℕ) : ((-1:ℤ)^i)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul];norm_num
  rw [h,one_mul]

theorem same {z : Bars} (h : Stable z) (s : Fin 4) (x : Letter → ℤ) :
    evl (alt s x) (lift z) = evl x (lift z) := by
  simp only [lift,plus,times_ev,scalar_ev,group.sign h.1 s x,group.sign h.2.1 s x,radial_fixed]
end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.Stable.shape
