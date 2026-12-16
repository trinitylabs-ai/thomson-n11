import BatchPairKron
import PairModelKronMaps
import PairModelKronBlend
import PairModelKronSites
import PairModelSites6

-- Begin PairModelKronAxes.lean

namespace Thomson.Radix.Kron
open Thomson.PairEdge Thomson.Sem Thomson.PairModel Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem powers_eval (z : ℝ) (n : ℕ) (h : n ≤ 24) :
    value (Curve.trig z) (table24 n) = 2^n * z^n := by
  induction n with
  | zero => simp [zero24,value,Curve.trig,cheb]
  | succ n ih =>
    rw [← sound (grow24 ⟨n,h⟩),Mixed.next_eval,ih (by omega),pow_succ,pow_succ]
    ring

theorem exchange {a : ℕ} {x y : Vec} (h : Done a x y)
    {R : ℝ} {X Y : ℕ → ℝ} (hf : ∀ i, good i = true →
      value Y (current a i) = R * X i) :
    value Y y = R * value X x := by
  induction h with
  | node h => rw [← Ideal.agrees_eval h.2,Ideal.sorted_eval,Mixed.send_eval h.1 hf]
  | append _ _ ha h1 h2 =>
    rw [← Ideal.agrees_eval ha,Four.plus,Collection.join_eval,h1,h2,value_append,mul_add]
  | start _ ha ih => rw [ih,Ideal.agrees_eval ha]

theorem axis_eval {r : ℕ} (hr : r < 3) {i : ℕ} (h : good i = true)
    {Y : ℕ → ℝ} (z v : ℝ)
    (hy : ∀ j, j ≤ axis r i → Y (atSlot r i j) = Curve.trig z j * v) :
    value Y (current r i) = (2:ℝ)^24 * (z^(axis r i) * v) := by
  simp only [good,decide_eq_true_eq] at h
  have h0 : axis r i ≤ 24 := by unfold axis; split_ifs <;> omega
  have h1 : ∀ u : Vec, u.all (fun a => decide (a.1 ≤ axis r i)) = true →
       value Y (u.map fun a => (atSlot r i a.1,a.2*((2^(24-axis r i):Nat):Int))) =
       2^(24-axis r i) * (value (Curve.trig z) u * v) := by
    intro u hu
    induction u with
    | nil => simp [value]
    | cons a u ih =>
      obtain ⟨j,c⟩ := a
      rw [List.all_cons,Bool.and_eq_true] at hu
      rw [List.map_cons,value,ih hu.2,value,hy j (of_decide_eq_true hu.1)]
      push_cast
      ring
  rw [current,if_neg (by omega),h1 _ (bound24 ⟨axis r i,by omega⟩),
    powers_eval z _ (by omega)]
  rw [← mul_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel h0,mul_assoc]

def ax0 (u v t : ℝ) (i : ℕ) := u^(ea i) * v^(eb i) * t^(ec i)
def ax1 (u v t : ℝ) (i : ℕ) := cheb (ea i) u * v^(eb i) * t^(ec i)
def ax2 (u v t : ℝ) (i : ℕ) := cheb (ea i) u * cheb (eb i) v * t^(ec i)
def ax3 (u v t : ℝ) (i : ℕ) := cheb (ea i) u * cheb (eb i) v * cheb (ec i) t

theorem abc (a b c : ℕ) (hb : b ≤ 12) (hc : c ≤ 24) :
    ea (pos a b c) = a ∧ eb (pos a b c) = b ∧ ec (pos a b c) = c := by
  unfold ea eb ec pos; omega

theorem ax1_eq (u v t : ℝ) (i : ℕ) (hi : good i = true) :
    value (ax1 u v t) (current 0 i) = 2^24 * ax0 u v t i := by
  have hs (j : ℕ) (_hj : j ≤ axis 0 i) :
      ax1 u v t (atSlot 0 i j) = Curve.trig u j * (v^eb i * t^ec i) := by
    have ht := abc j (eb i) (ec i) (by unfold eb;omega) (by unfold ec;omega)
    simp only [atSlot,if_pos,ax1,ht.1,ht.2.1,ht.2.2,Curve.trig,mul_assoc]
  rw [axis_eval (by decide : 0<3) hi _ _ hs]
  simp only [axis,if_pos,ax0,mul_assoc]

theorem ax2_eq (u v t : ℝ) (i : ℕ) (hi : good i = true) :
    value (ax2 u v t) (current 1 i) = 2^24 * ax1 u v t i := by
  have hs (j : ℕ) (hj : j ≤ axis 1 i) :
      ax2 u v t (atSlot 1 i j) = Curve.trig v j * (cheb (ea i) u * t^ec i) := by
    change j ≤ eb i at hj
    have ht := abc (ea i) j (ec i) (by unfold eb at hj;omega) (by unfold ec;omega)
    simp only [atSlot,if_neg (by decide : ¬ (1:ℕ)=0),if_pos,ax2,ht.1,ht.2.1,ht.2.2,Curve.trig]
    ring
  rw [axis_eval (by decide : 1<3) hi _ _ hs]
  change _ * (v^eb i * _) = _
  unfold ax1;ring

theorem ax3_eq (u v t : ℝ) (i : ℕ) (hi : good i = true) :
    value (ax3 u v t) (current 2 i) = 2^24 * ax2 u v t i := by
  have hs (j : ℕ) (hj : j ≤ axis 2 i) :
      ax3 u v t (atSlot 2 i j) = Curve.trig t j * (cheb (ea i) u * cheb (eb i) v) := by
    change j ≤ ec i at hj
    have ht := abc (ea i) (eb i) j (by unfold eb;omega) (by unfold ec at hj;omega)
    simp only [atSlot,if_neg (by decide : ¬ (2:ℕ)=0),if_neg (by decide : ¬ (2:ℕ)=1),
      ax3,ht.1,ht.2.1,ht.2.2,Curve.trig]
    ring
  rw [axis_eval (by decide : 2<3) hi _ _ hs]
  change _ * (t^ec i * _) = _
  unfold ax2;ring

theorem expand_all {x y z r : Vec} (a : Done 0 x y) (b : Done 1 y z)
    (c : Done 2 z r) (u v t : ℝ) :
    value (ax3 u v t) r = 2^72 * value (ax0 u v t) x := by
  rw [exchange c (ax3_eq u v t),exchange b (ax2_eq u v t),exchange a (ax1_eq u v t)]
  ring

def xy (p : Config) (u : Inj 3) (f : ℝ → ℝ → ℝ → ℕ → ℝ) :=
  f (dt p (u 0,u 1)) (dt p (u 0,u 2)) (dt p (u 1,u 2))
def observe (p : Config) (f : ℝ → ℝ → ℝ → ℕ → ℝ) (i : ℕ) :=
  orbit (fun u => xy p u f i)
theorem integrate (p : Config) (f : ℝ → ℝ → ℝ → ℕ → ℝ) (v : Vec) :
    value (observe p f) v = orbit (fun u => value (xy p u f) v) := by
  induction v with
  | nil => simp [value,orbit]
  | cons t v ih =>
    obtain ⟨i,c⟩ := t
    rw [value,ih]
    simp only [observe,orbit,value,sum_add_distrib,← mul_sum]
    ring

theorem sort_cost (p : Config) (i : ℕ) (hi : good i = true) :
    value (Four.sample p) (current 3 i) = 1 * observe p ax3 i := by
  have ht (a b c : ℕ) (hb : b ≤ 12) (hc : c ≤ 24) :
      Four.sample p ((13*a+b)*25+c) = mixedValue p (a,b,c) := by
    simp only [Four.sample,Four.tr24,show ((13*a+b)*25+c)/325=a by omega,
       show ((13*a+b)*25+c)/25%13=b by omega,show ((13*a+b)*25+c)%25=c by omega]
  have he : observe p ax3 i = mixedValue p (ea i,eb i,ec i) := by
    apply congrArg orbit
    funext u
    simp only [xy,ax3,Thomson.Mix.tripleTerm,Thomson.Mix.factorT,Thomson.Mix.seqT,dt,mul_one,mul_assoc]
  have hh (a b c : ℕ) (h : a+b+c ≤ 24) :
      Four.sample p (Four.tag24 a b c) = mixedValue p (a,b,c) := by
    have h1 := Thomson.Mix.swap12 p a b c
    have h2 := Thomson.Mix.swap23 p a b c
    have h3 := (Thomson.Mix.swap12 p a c b).trans h2
    have h4 := (Thomson.Mix.swap23 p b a c).trans h1
    have h5 := (Thomson.Mix.swap23 p c a b).trans h3
    simp only [Four.tag24,Mixed.asc]
    split_ifs <;> rw [ht _ _ _ (by omega) (by omega)]
    · exact h2
    · exact h3
    · exact h1
    · exact h4
    · exact h5
  rw [current,if_pos rfl,value,value,Int.cast_one,add_zero,he,hh _ _ _ (of_decide_eq_true hi)]

theorem sweep (p : Config) {x y : Vec} (h : family x y) :
    value (Four.sample p) y = 2^72 * value (moment p) x := by
  obtain ⟨u,v,w,hu,hv,hw,hy⟩ := h
  change _ = 2^72 * value (observe p ax0) x
  rw [exchange hy (sort_cost p),one_mul,integrate,integrate,← Mixed.orbit_mul]
  apply congrArg orbit
  funext q
  exact expand_all hu hv hw _ _ _

theorem paid {w v : Window} {p : Config} {e : Edge} {m : ℝ} (h : Support v p m e)
    {x y : Vec} {q : ℕ} {a : Collection.Arm} (hp : Port.priced (den q) y a)
    (hxy : family x y) (hq : 0 < q) (hx : 0 ≤ value (moment p) x) :
    0 ≤ Collection.price (Wire.tape w p e) a := by
  apply Port.main _ h.unit h.separated _ hp (by unfold den;positivity)
  rw [sweep p hxy]
  positivity

end
end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.paid

-- Begin PairModelKronPay.lean

namespace Thomson.Radix.Kron
open Thomson.PairModel Thomson.PairEdge Collection
noncomputable section
set_option maxHeartbeats 900000

def Pays (f : ℕ → ℝ) : List Arm → Prop
  | [] => True
  | t::ts => 0 ≤ value f t.2 ∧ Pays f ts

theorem mixed {f : ℕ → ℝ} {xs : List Arm} {z : Vec} (h : Blend xs z)
    (hx : Pays f xs) : 0 ≤ value f z := by
  rw [← Ideal.agrees_eval h]
  clear h
  induction xs with
  | nil => simp [addAll,value]
  | cons t xs ih =>
    obtain ⟨a,b⟩ := t
    rw [Pays] at hx
    rw [addAll,Four.plus,join_eval,value_scale]
    exact add_nonneg (mul_nonneg (by simp) hx.1) (ih hx.2)

end
end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.mixed

-- Begin PairModelKronSitesSound.lean

namespace Thomson.Radix.Kron
open Thomson.PairModel Thomson.PairEdge Collection
noncomputable section
set_option maxHeartbeats 1600000

theorem site_physical (p : Config) (e : Edge) (i : ℕ) (h : Mixed.canD i = true)
    (hi : i ≤ 221) : moment p (siteSlot i) = B6.DX p e i := by
  rw [Mixed.DX_lo p e i h (by omega),siteSlot]
  simp only [Mixed.canD,if_neg (by omega : ¬ 3900 < i),Bool.and_eq_true,
    Mixed.allow,decide_eq_true_eq] at h
  rw [tagged p _ _ _ (le_trans h.1.2 (by decide : 16 ≤ 24)),coordinate,atPow]
  apply congrArg orbit
  funext u
  simp only [onSites,mul_assoc,mul_one]

theorem site_cost (p : Config) (e : Edge) (v : Vec)
    (h : v.all (fun a => Mixed.canD a.1 && a.1 ≤ 221) = true) :
    value (moment p) (v.map (fun a => (siteSlot a.1,a.2))) =
      value (B6.DX p e) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,value,value,site_physical p e i h.1.1 h.1.2,ih h.2]

theorem sites {p : Config} {q : ℕ} {u : Vec} {t : Arm}
    (e : Edge) (h : Sites q u t) (hv : 0 ≤ value (moment p) u) :
    0 ≤ price (B6.DX p e) t := by
  have he := Ideal.agrees_eval h.2.2 (moment p)
  rw [value_scale,value_scale,Ideal.sorted_eval,site_cost p e _ h.2.1] at he
  apply div_nonneg _ (by positivity)
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr h.1)
  rw [← Int.cast_natCast (R:=ℝ),← he]
  positivity

theorem opposite_price (x : ℕ → ℝ) (t : Arm) :
    price x (opposite t) = -(price x t) := by
  simp [price,opposite,value_scale,neg_div]
end
end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.sites

-- Begin PairModelProofSites6.lean
namespace Thomson.Radix.Kron.Sites6
open Thomson.PairModel Thomson.PairEdge Collection Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

theorem nonneg {p : Config} {e : Edge} {m : ℝ} (h : Support loose p m e) :
    0 ≤ price (B6.DX p e) out := by
  apply sites e ok
  apply mixed mix
  exact ⟨folded h D6A.valid D6A.folded0 (ordinary loose),
    folded h D6E.valid D6E.folded0 (minor loose),
    folded h D6G.valid D6G.folded0 (determinant loose), trivial⟩

end
end Thomson.Radix.Kron.Sites6
#print axioms Thomson.Radix.Kron.Sites6.nonneg
