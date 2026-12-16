import PairModelMixedRaw
import BatchPairMass
import BatchPairSolid

-- Begin PairModelMixedSound.lean

/-! Semantics of the two changes of basis in the D16 ↔ T24 shared rows.
No reciprocal coordinate has been relaxed to an independent scalar here. -/
namespace Thomson.Radix.Mixed
open Thomson.PairModel Thomson.Sem Thomson.Mix Finset
open Thomson.PairEdge
noncomputable section
set_option maxHeartbeats 1800000

theorem next_eval (z : ℝ) (v : Vec) :
    value (Curve.trig z) (next v) = 2*z * value (Curve.trig z) v := by
  induction v with
  | nil => simp [next,value]
  | cons a v ih =>
    obtain ⟨j,c⟩ := a
    unfold next at ih ⊢
    rw [List.flatMap_cons,value_append,ih,value_scale,Curve.products_eval,value]
    rw [show Curve.trig z 1 = z by rfl]
    ring

theorem powers_eval (z : ℝ) (n : ℕ) (h : n ≤ 16) :
    value (Curve.trig z) (powers n) = 2^n * z^n := by
  induction n with
  | zero => simp [initial.1,value,Curve.trig,cheb]
  | succ n ih =>
    rw [← sound (grow ⟨n,h⟩),next_eval,ih (by omega),pow_succ,pow_succ]
    ring

theorem polar_eval (z : ℝ) (n : ℕ) (h : n ≤ 16) :
    value (Curve.trig z) (polar n) = 8^n * (1+z) * cheb n (1-(1+z)^2/2) := by
  have h0 : value (Curve.trig z) (polar 0) = 1+z := by simp [initial.2.1,value,Curve.trig,cheb]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [h0,cheb]
    | 1 =>
      rw [← sound initial.2.2,Curve.step_eval,h0]
      simp only [cheb]
      ring
    | k+2 =>
      rw [← sound (recurrence ⟨k,by omega⟩),follow,value_append,value_scale,value_scale,
        Curve.step_eval,ih (k+1) (by omega) (by omega),ih k (by omega) (by omega),
        cheb_succ_succ,pow_add,pow_add]
      push_cast
      ring

theorem polar_nu {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (n : ℕ) (h : n ≤ 16) :
    value (nu p) (polar n) = 8^n * mixedValue p (0,0,n) := by
  rw [Curve.nu_eval,mixed_one hs hc,pair_marginal hs hc,← mul_div_assoc,mul_sum]
  refine congrArg (fun x : ℝ => x/55) (sum_congr rfl fun e he => ?_)
  rw [polar_eval _ _ h,show 1+(d p e-1)=d p e by ring,d_sq hs,
    show 1-(2-2*dt p e)/2 = dt p e by ring,div_eq_iff (d_pos hc he).ne']
  ring

def arg (p : Config) (i : ℕ) : ℝ :=
  if i < 34 then nu p i
  else mixedValue p ((i-34)/289,(i-34)/17%17,(i-34)%17)

theorem arg_nu (p : Config) {i : ℕ} (h : i < 34) : arg p i = nu p i := by
  rw [arg,if_pos h]

theorem arg_pack (p : Config) (a b c : ℕ) (hb : b ≤ 16) (hc : c ≤ 16) :
    arg p (34+(a*17+b)*17+c) = mixedValue p (a,b,c) := by
  rw [arg,if_neg (by omega),
    show (34+(a*17+b)*17+c-34)/289 = a by omega,
    show (34+(a*17+b)*17+c-34)/17%17 = b by omega,
    show (34+(a*17+b)*17+c-34)%17 = c by omega]

theorem arg_tag (p : Config) (a b c : ℕ) (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) :
    arg p (tag a b c) = orbit (tripleTerm p a b c) := by
  have h1 := swap12 p a b c
  have h2 := swap23 p a b c
  have h3 := (swap12 p a c b).trans h2
  have h4 := (swap23 p b a c).trans h1
  have h5 := (swap23 p c a b).trans h3
  simp only [tag,asc]
  split_ifs <;> rw [arg_pack p _ _ _ (by assumption) (by assumption)]
  · rfl
  · exact h2
  · exact h3
  · exact h1
  · exact h4
  · exact h5

theorem arg_pair (p : Config) {i : ℕ} (hl : 34 ≤ i) (hu : i ≤ 50) :
    arg p i = mixedValue p (0,0,i-34) := by
  simp only [arg,if_neg (by omega : ¬i < 34),
    show (i-34)/289=0 by omega, show (i-34)/17%17=0 by omega,show (i-34)%17=i-34 by omega]

theorem arg_one (p : Config) : arg p 34 = 1 := by
  rw [arg_pair p (by decide) (by decide)]
  norm_num [mixedValue,orbit,tripleTerm,factorT,seqT,cheb,moment_sizes.2.2.2.1]

theorem toNu_eval {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (i : ℕ) (hu : i ≤ 50) :
    value (nu p) (toNu polar i) = (8:ℝ)^16 * arg p i := by
  unfold toNu
  split
  next h => rw [arg_nu p h,value,value,add_zero]; norm_num
  next h =>
    rw [value_scale,polar_nu hs hc _ (by omega),arg_pair p (by omega) hu]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]

theorem send_eval {x y : ℕ → ℝ} {m : ℕ → Vec} {q : ℝ} {v : Vec}
    {f : ℕ → Bool} (h : v.all (fun a => f a.1) = true)
    (hn : ∀ i, f i = true → value x (m i) = q*y i) :
    value x (push m v) = q * value y v := by
  induction v with
  | nil => simp [push,value]
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h
    unfold push at ih ⊢
    rw [List.flatMap_cons,value_append,value_scale,ih h.2,hn i h.1,value]
    ring

theorem junction_zero {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p) :
    value (arg p) junction = 0 := by
  have h := sound done (nu p)
  rw [send_eval (f:=fun i => decide (i ≤ 50)) allowed
        (fun i h => toNu_eval hs hc i (of_decide_eq_true h)),value] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end
end Thomson.Radix.Mixed
#print axioms Thomson.Radix.Mixed.junction_zero

-- Begin PairModelMixedDomain.lean

namespace Thomson.Radix.Mixed
open Thomson.PairModel Thomson.Sem Finset Thomson.PairEdge
open Thomson.Radix.Collection.B6
noncomputable section
set_option maxHeartbeats 1800000

theorem orbit_mul {k : ℕ} (f : Inj k → ℝ) (a : ℝ) :
    orbit (fun u => a * f u) = a * orbit f := by
  simp only [orbit,← mul_sum,mul_div_assoc]

def edgeValue (p : Config) (i j : Fin 3) (u : Inj 3) : ℕ → ℝ :=
  Curve.trig (dt p (u i,u j))

def allowedVec (v : Vec) := v.all (fun t => decide (t.1 ≤ 16)) = true

theorem lift_right (p : Config) (a b : ℕ) (t : ℤ) (v : Vec) (ha : a ≤ 16)
    (hb : b ≤ 16) (hv : allowedVec v) :
    value (arg p) (v.map fun c => (tag a b c.1,t*c.2)) =
    (t:ℝ) * orbit (fun u : Inj 3 =>
      edgeValue p 0 1 u a * edgeValue p 0 2 u b * value (edgeValue p 1 2 u) v) := by
  induction v with
  | nil => simp [value,orbit]
  | cons c v ih =>
    obtain ⟨i,z⟩ := c
    simp only [allowedVec,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [List.map_cons,value,ih hv.2,arg_tag p _ _ _ ha hb hv.1]
    change (↑(t*z):ℝ) * orbit (fun u : Inj 3 =>
      edgeValue p 0 1 u a * edgeValue p 0 2 u b * edgeValue p 1 2 u i) + _ = _
    simp only [value,orbit,mul_add,show ∀ u : Inj 3,
      edgeValue p 0 1 u a * edgeValue p 0 2 u b * ((z:ℝ) * edgeValue p 1 2 u i) =
      (z:ℝ) * (edgeValue p 0 1 u a * edgeValue p 0 2 u b * edgeValue p 1 2 u i) from
      fun u => by ring,sum_add_distrib,← mul_sum,Int.cast_mul]
    ring

theorem lift_middle (p : Config) (a : ℕ) (t : ℤ) (w v : Vec) (ha : a ≤ 16)
    (hw : allowedVec w) (hv : allowedVec v) :
    value (arg p) (w.flatMap fun b => v.map fun c => (tag a b.1 c.1,t*b.2*c.2)) =
    (t:ℝ) * orbit (fun u : Inj 3 =>
      edgeValue p 0 1 u a * value (edgeValue p 0 2 u) w * value (edgeValue p 1 2 u) v) := by
  induction w with
  | nil => simp [value,orbit]
  | cons b w ih =>
    obtain ⟨i,z⟩ := b
    simp only [allowedVec,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hw
    rw [List.flatMap_cons,value_append,ih hw.2,lift_right p _ _ (t*z) v ha hw.1 hv]
    simp only [value,orbit,mul_add,add_mul,show ∀ u : Inj 3,
      edgeValue p 0 1 u a * ((z:ℝ) * edgeValue p 0 2 u i) * value (edgeValue p 1 2 u) v =
      (z:ℝ) * (edgeValue p 0 1 u a * edgeValue p 0 2 u i * value (edgeValue p 1 2 u) v)
      from fun u => by ring,sum_add_distrib,← mul_sum,Int.cast_mul]
    ring

theorem lift_eval (p : Config) (x y z : Vec)
    (hx : allowedVec x) (hy : allowedVec y) (hz : allowedVec z) :
    value (arg p) (lift x y z) = orbit (fun u : Inj 3 =>
      value (edgeValue p 0 1 u) x * value (edgeValue p 0 2 u) y * value (edgeValue p 1 2 u) z) := by
  induction x with
  | nil => simp [lift,value,orbit]
  | cons a x ih =>
    obtain ⟨i,t⟩ := a
    simp only [allowedVec,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hx
    unfold lift at ih ⊢
    rw [List.flatMap_cons,value_append,ih hx.2,lift_middle p i t y z hx.1 hy hz]
    simp only [value,orbit,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    ring

theorem lift_powers (p : Config) (a b c : ℕ) (h : a+b+c ≤ 16) :
    value (arg p) (lift (powers a) (powers b) (powers c)) =
    (2:ℝ)^(a+b+c) * coordinate (k:=3) p [(0,1,a),(0,2,b),(1,2,c)] := by
  rw [lift_eval p _ _ _ (limited ⟨a,by omega⟩) (limited ⟨b,by omega⟩) (limited ⟨c,by omega⟩),
    coordinate,← orbit_mul]
  apply congrArg orbit
  funext u
  unfold edgeValue
  rw [powers_eval _ a (by omega),powers_eval _ b (by omega),powers_eval _ c (by omega)]
  simp only [onSites,pow_add]
  ring

theorem transfer4 (p : Config) (a b c : ℕ) :
    coordinate (k:=4) p [(0,1,a),(0,2,b),(1,2,c)] =
    coordinate (k:=3) p [(0,1,a),(0,2,b),(1,2,c)] := by
  let F := fun u : Inj 3 => onSites p u [(0,1,a),(0,2,b),(1,2,c)]
  refine Eq.trans ?_ (orbit_tail (by decide : 3 < 11) F)
  exact permutation ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1)))
    (fun u : Inj 4 => F (tailSites u))

end
end Thomson.Radix.Mixed

-- Begin PairModelMixedCurve.lean

namespace Thomson.Radix.Mixed
open Thomson.PairModel Thomson.Sem Finset Thomson.PairEdge
open Thomson.PairModel.Layout Thomson.FixedRows.B6 Thomson.Radix.Collection.B6
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400

theorem DX_lo (p : Config) (e : Edge) (i : ℕ) (h : canD i = true) (l : i ≤ 3900) :
    DX p e i = coordinate (k:=3) p
      [(0,1,(tripD i).1),(0,2,(tripD i).2.1),(1,2,(tripD i).2.2)] := by
  simp only [canD,if_neg (by omega : ¬ 3900 < i),Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨h₀,_⟩,h₁⟩ := h
  by_cases h₂ : i ≤ 17
  · rw [dx_pair p e h₀ h₂,← marginal3,tripD,if_pos h₂]
    simp only [coordinate,onSites,pow_zero,one_mul]
  rw [DX,withOne,if_neg (by omega),Dval,d16Mode,if_neg (by omega),if_neg h₂,
    tripD,if_neg h₂]
  by_cases h₃ : i ≤ 221
  · rw [if_pos h₃,if_pos h₃,orbit3Mode,rawOrbit_eval]
  obtain ⟨⟨a,b⟩,c⟩ := h₁.resolve_left h₃
  rw [if_neg h₃,if_pos l,if_neg h₃,orbit4Mode,rawOrbit_eval,← transfer4]
  simp only [coordinate,onSites,a,b,c,pow_zero,one_mul]

theorem sendD_eval (p : Config) (e : Edge) (i : ℕ) (h : canD i = true) :
    value (arg p) (sendD powers i) = (2:ℝ)^16 * DX p e i := by
  by_cases l : 3900 < i
  · rw [canD,if_pos l,decide_eq_true_eq] at h
    rw [sendD,if_pos l,value,value,add_zero,arg_nu p (by omega),dx_nu p e l h]
    norm_num
  rw [DX_lo p e i h (by omega)]
  simp only [canD,if_neg l,Bool.and_eq_true,allow,decide_eq_true_eq] at h
  simp only [sendD,if_neg l,value_scale]
  rw [lift_powers p _ _ _ h.1.2]
  push_cast
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h.1.2]

theorem sendT_eval (p : Config) (e : Edge) (i : ℕ) (h : canT i = true) :
    arg p (sendT i) = TX p e i := by
  by_cases l : 550 < i
  · rw [canT,if_pos l,decide_eq_true_eq] at h
    rw [sendT,if_pos l,TX,withOne,if_neg (by omega : i ≠ 0),Tval,t24Mode,if_pos (by omega : i ≤ 599),
      t24Global,if_neg (by omega : i ≠ 0),if_neg (by omega : ¬i ≤ 550)]
    by_cases hi : i = 551
    · rw [if_pos hi,if_pos hi,arg_nu p (by decide),Mode.eval]
    · rw [if_neg hi,if_neg hi,if_pos (by omega),arg_nu p (by omega),Mode.eval]
  rw [sendT,if_neg l]
  by_cases hi : i = 0
  · rw [if_pos hi,arg_one,TX,withOne,if_pos hi]
  rw [canT,if_neg l,if_neg hi,allow,decide_eq_true_eq] at h
  rw [if_neg hi,arg_tag p _ _ _ (by omega) (by omega) (by omega),TX,withOne,if_neg hi,T_agrees p e i
    (Or.inl (by omega)),show i = 1+(i-1) by omega,triple_id p e (i-1) (by omega)]
  simp only [tripT,Nat.add_sub_cancel_left,Thomson.Mix.rawT]

theorem right_eq (p : Config) (e : Edge) (v : Vec) (h : v.all (fun a => canT a.1) = true) :
    value (arg p) (v.map fun a => (sendT a.1,a.2)) = value (TX p e) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,value,value,sendT_eval p e i h.1,ih h.2]

theorem clear_den {d t q u v : ℝ} (hd : 0 < d) (ht : 0 < t) (hq : 0 < q)
    (h : t * (q*u) + q*d*v = 0) : u/d + v/t = 0 := by
  have hh : u*t + d*v = 0 :=
    (mul_eq_zero.mp (show q * (u*t + d*v) = 0 by linear_combination h)).resolve_left hq.ne'
  field_simp
  linear_combination hh

theorem shared_zero {p : Config} (hs : OnUnitSphere p) (hc : NoCollisions p) (e : Edge) :
    Collection.price (DX p e) shared_d + Collection.price (TX p e) shared_t = 0 := by
  have ht : 0 < (shared_t.1:ℝ) := Nat.cast_pos.mpr (by decide +kernel)
  have hd : 0 < (shared_d.1:ℝ) := Nat.cast_pos.mpr (by decide +kernel)
  have h := sound fused (arg p)
  rw [joined,value_append,value_scale,value_scale,left,right,
    send_eval (f:=canD) leftOK (sendD_eval p e),right_eq p e _ rightOK,junction_zero hs hc] at h
  push_cast at h
  rw [show (2:ℝ)^16 = 65536 by norm_num] at h
  exact clear_den hd ht (show (0:ℝ) < 65536 by norm_num) h

end
end Thomson.Radix.Mixed
#print axioms Thomson.Radix.Mixed.shared_zero
