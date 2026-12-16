import BatchPairFour
import PairModelFourMaps

-- Begin PairModelFourAxes.lean

namespace Thomson.Radix.Four
open Finset Collection Mixed Thomson.Sem Thomson.PairModel Thomson.CapHigh
open Thomson.PairEdge (Config)
noncomputable section
set_option maxHeartbeats 1900000

theorem exchange {a : ℕ} {x y : Vec} (h : Done a x y)
    {R : ℝ} {X Y : ℕ → ℝ} (hf : ∀ i, good i = true →
      value Y (current a i) = R * X i) :
    value Y y = R * value X x := by
  induction h with
  | node h => rw [← Ideal.agrees_eval h.2,Ideal.sorted_eval,send_eval h.1 hf]
  | append _ _ ha h1 h2 =>
    rw [← Ideal.agrees_eval ha,plus,join_eval,h1,h2,value_append,mul_add]
  | start _ ha ih => rw [ih,Ideal.agrees_eval ha]

theorem axis_eval {A : ℕ} (hA : A < 3) {i : ℕ} (h : good i = true)
    {Y : ℕ → ℝ} (z r : ℝ)
    (hy : ∀ j, j ≤ 12 → Y (slot A i j) = Curve.trig z j * r) :
    value Y (current A i) = (2:ℝ)^12 * (z^(arg A i) * r) := by
  simp only [good,decide_eq_true_eq] at h
  have h0 : arg A i ≤ 12 := by unfold arg; split_ifs <;> omega
  have h1 : ∀ v : Vec, v.all (fun a => decide (a.1 ≤ 12)) = true →
       value Y (v.map fun p => (slot A i p.1,p.2*((2^(12-arg A i):Nat):Int))) =
       2^(12-arg A i) * (value (Curve.trig z) v * r) := by
    intro v hv
    induction v with
    | nil => simp [value]
    | cons a v ih =>
      obtain ⟨j,c⟩ := a
      rw [List.all_cons,Bool.and_eq_true] at hv
      rw [List.map_cons,value,ih hv.2,value,hy j (of_decide_eq_true hv.1)]
      push_cast
      ring
  have h2 : ∀ k : Fin 13, (powers k.val).all (fun a => decide (a.1 ≤ 12)) = true := by
    decide +kernel
  rw [current,if_neg (by omega),table,h1 _ (h2 ⟨arg A i,by omega⟩),
    powers_eval z _ (by omega)]
  rw [← mul_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel h0,mul_assoc]

def ax1 (u v t : ℝ) (i : ℕ) := cheb (ea i) u * v^(eb i) * t^(ec i)
def ax2 (u v t : ℝ) (i : ℕ) := cheb (ea i) u * cheb (eb i) v * t^(ec i)
def ax3 (u v t : ℝ) (i : ℕ) := cheb (ea i) u * cheb (eb i) v * cheb (ec i) t

theorem slot_abc {a b : ℕ} (c : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) :
    ea (16*a+b+256*c) = a ∧ eb (16*a+b+256*c) = b ∧ ec (16*a+b+256*c) = c := by
  unfold ea eb ec; omega

theorem ax1_eq (u v t : ℝ) (i : ℕ) (hi : good i = true) :
    value (ax1 u v t) (current 0 i) = 2^12 * mon u v t i := by
  have hc := hi
  simp only [good,decide_eq_true_eq] at hc
  have hs (j : ℕ) (hj : j ≤ 12) :
      ax1 u v t (slot 0 i j) = Curve.trig u j * (v^eb i * t^ec i) := by
    have ht := slot_abc (ec i) hj hc.2.1
    simp only [slot,if_pos,ax1,ht.1,ht.2.1,ht.2.2,Curve.trig,mul_assoc]
  rw [axis_eval (by decide : 0<3) hi _ _ hs]
  simp only [arg,if_pos,mon,ea,eb,ec,mul_assoc]

theorem ax2_eq (u v t : ℝ) (i : ℕ) (hi : good i = true) :
    value (ax2 u v t) (current 1 i) = 2^12 * ax1 u v t i := by
  have hc := hi
  simp only [good,decide_eq_true_eq] at hc
  have hs (j : ℕ) (hj : j ≤ 12) :
      ax2 u v t (slot 1 i j) = Curve.trig v j * (cheb (ea i) u * t^ec i) := by
    have ht := slot_abc (ec i) hc.1 hj
    simp only [slot,if_neg (by decide : ¬ (1:ℕ)=0),if_pos,ax2,ht.1,ht.2.1,ht.2.2,Curve.trig]
    ring
  rw [axis_eval (by decide : 1<3) hi _ _ hs]
  change _ * (v^eb i * _) = _
  unfold ax1;ring

theorem ax3_eq (u v t : ℝ) (i : ℕ) (hi : good i = true) :
    value (ax3 u v t) (current 2 i) = 2^12 * ax2 u v t i := by
  have hc := hi
  simp only [good,decide_eq_true_eq] at hc
  have hs (j : ℕ) (_hj : j ≤ 12) :
      ax3 u v t (slot 2 i j) = Curve.trig t j * (cheb (ea i) u * cheb (eb i) v) := by
    have ht := slot_abc j hc.1 hc.2.1
    simp only [slot,if_neg (by decide : ¬ (2:ℕ)=0),if_neg (by decide : ¬ (2:ℕ)=1),
      ax3,ht.1,ht.2.1,ht.2.2,Curve.trig]
    ring
  rw [axis_eval (by decide : 2<3) hi _ _ hs]
  change _ * (t^ec i * _) = _
  unfold ax2;ring

theorem expand_all {x y z r : Vec} (a : Done 0 x y) (b : Done 1 y z)
    (c : Done 2 z r) (u v t : ℝ) :
    value (ax3 u v t) r = 2^36 * value (mon u v t) x := by
  rw [exchange c (ax3_eq u v t),exchange b (ax2_eq u v t),exchange a (ax1_eq u v t)]
  ring

end
end Thomson.Radix.Four
#print axioms Thomson.Radix.Four.expand_all

-- Begin PairModelFourProj.lean
namespace Thomson.Radix.Four
open Finset Collection Mixed Thomson.Sem Thomson.PairModel Thomson.CapHigh Thomson.Mix
open Thomson.PairEdge (Config)
noncomputable section
set_option maxHeartbeats 2600000
def sample (p : Config) (i : ℕ) := mixedValue p (tr24 i)
def obs (p : Config) (i : ℕ) := bvEval p (fun x y z => ax3 x y z i)
theorem tag_eval (p : Config) (a b c : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hc : c ≤ 12) :
    sample p (tag24 a b c) = mixedValue p (a,b,c) := by
  have ht (i j k : ℕ) (hj : j ≤ 12) (hk : k ≤ 12) :
      sample p ((13*i+j)*25+k) = mixedValue p (i,j,k) := by
    simp only [sample,tr24,show ((13*i+j)*25+k)/325=i by omega,
       show ((13*i+j)*25+k)/25%13=j by omega,show ((13*i+j)*25+k)%25=k by omega]
  have h1 := swap12 p a b c
  have h2 := swap23 p a b c
  have h3 := (swap12 p a c b).trans h2
  have h4 := (swap23 p b a c).trans h1
  have h5 := (swap23 p c a b).trans h3
  simp only [tag24,asc]
  split_ifs <;> rw [ht _ _ _ (by assumption) (by assumption)]
  · exact h2
  · exact h3
  · exact h1
  · exact h4
  · exact h5

theorem sat (p : Config) (a b c : ℕ) :
    D (TT p) (fun x y z => cheb a x * cheb b y * cheb c z) / 990 =
      mixedValue p (a,b,c) := by
  rw [D,← sum_filter]
  change (∑ x ∈ triples, cheb a (TT p x.2.1 x.1) * cheb b (TT p x.2.2 x.1) *
    cheb c (TT p x.2.1 x.2.2)) / 990 = _
  have ht : mixedValue p (a,b,c) = (∑ x ∈ triples, Rest.basis p (a,b,c) x)/990 :=
    three_average (Rest.basis p (a,b,c))
  rw [ht]
  refine congrArg (fun r : ℝ => r/990) (sum_congr rfl fun x _ => ?_)
  rw [TT_symm p x.2.1 x.1,TT_symm p x.2.2 x.1]
  rfl

theorem repeated (p : Config) (k : ℕ) :
    PS (TT p) (cheb k) / 110 = mixedValue p (0,0,k) := by
  have h : mixedValue p (k,0,0) = mixedValue p (0,0,k) :=
    (swap12 p 0 k 0).trans (swap23 p 0 0 k)
  rw [← h,← sat]
  simp only [cheb,mul_one,D_first (TT p) (TT_symm p)]
  ring

theorem pair_sample (p : Config) (a b : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) :
    value (sample p) (again a b) = 20 * (PS (TT p) (fun z => cheb a z * cheb b z)/110) := by
  have h0 (n : ℕ) (hn : n ≤ 24) : sample p n = PS (TT p) (cheb n)/110 := by
    rw [sample,tr24,show n/325=0 by omega,show n/25%13=0 by omega,
      show n%25=n by omega,repeated]
  have hc : Thomson.Sem.dist a b ≤ 24 := by unfold Thomson.Sem.dist; split <;> omega
  change value (sample p) [(a+b,10),(Thomson.Sem.dist a b,10)] = _
  rw [value,value,value,h0 _ (by omega),h0 _ hc]
  simp only [PS,← sum_filter,cheb_prod,← sum_div,sum_add_distrib]
  push_cast
  ring

theorem plus3 (p : Config) (f g h : ℝ → ℝ) :
    PS (TT p) (fun r => f r + g r + h r) = PS (TT p) f + PS (TT p) g + PS (TT p) h := by
  simp only [PS,← sum_filter,sum_add_distrib]

theorem cheb_diag (k : ℕ) : cheb k 1 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | n+2 => rw [cheb_succ_succ,ih n (by omega),ih (n+1) (by omega)]; norm_num

theorem collapse_eval (p : Config) (i : ℕ) (hi : good i = true) :
    value (sample p) (current 3 i) = 180 * obs p i := by
  simp only [good,decide_eq_true_eq] at hi
  have hh : sample p 0 = 1 := arg_one p
  rw [current,if_pos rfl,collapse,value_append,value_append,value_append,value,value,value,
    tag_eval p _ _ _ hi.1 hi.2.1 hi.2.2,hh,
    pair_sample p _ _ hi.1 hi.2.1,pair_sample p _ _ hi.2.1 hi.2.2,pair_sample p _ _ hi.1 hi.2.2]
  unfold obs ax3 bvEval
  rw [sat]
  simp only [cheb_diag,mul_one,one_mul,plus3]
  push_cast
  ring

theorem obs_value {p : Config} (hs : OnUnitSphere p) (v : Vec) :
    value (obs p) v = bvEval p (fun u s t => value (ax3 u s t) v) := by
  induction v with
  | nil => simp [bv_normalization hs,byTriple,value]
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    rw [value,ih]
    simp only [obs,bv_normalization hs,byTriple,value,sum_add_distrib,add_div,← mul_sum,mul_div_assoc]

theorem family_ok {w : Window} {p : Config} {m : ℝ} {e : Edge} (hp : Support w p m e)
    {x y t : Vec} (h : Built 0 x y) (g : family x t) : 0 ≤ value (sample p) t := by
  obtain ⟨u,v,z,a,b,c,r⟩ := g
  rw [exchange r (collapse_eval p),obs_value hp.unit z]
  have ht : bvEval p (fun x y t => value (ax3 x y t) z) =
      2^36 * bvEval p (fun u v t => value (mon u v t) x) := by
    simp only [bv_normalization hp.unit,byTriple,expand_all a b c,← mul_sum,mul_div_assoc]
  rw [ht]
  exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (built_eval hp h))
end
end Thomson.Radix.Four
#print axioms Thomson.Radix.Four.family_ok
