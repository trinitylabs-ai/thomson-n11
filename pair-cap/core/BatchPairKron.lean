import PairModelRestSmaller
import BatchPairRestMaps
import PairModelKronGrade
import PairModelKronSpace
import BatchPairPanels
import BatchPairTests
import BatchPairPort

-- Begin PairModelSmallRest.lean

namespace Thomson.Radix.Rest
open Collection Wire Unseen Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 1600000
theorem rest10 {p : Config} {m : ℝ} {e : Edge} (h : Support w10 p m e) :
    0 ≤ price (tape w10 p e) U10.remaining :=
  pack_nonneg init10.1 validBudget10.1 (by decide +kernel) init10.2 h terms10 take10

theorem free10 {p : Config} {m : ℝ} {e : Edge} (h : Support w10 p m e) :
    0 ≤ price (tape w10 p e) U10.untouched :=
  payout init10.1 validBudget10.1 (by decide +kernel) init10.2 h good10 equals10

theorem rest11 {p : Config} {m : ℝ} {e : Edge} (h : Support w11 p m e) :
    0 ≤ price (tape w11 p e) U11.remaining :=
  pack_nonneg init11.1 validBudget11.1 (by decide +kernel) init11.2 h terms11 take11

theorem free11 {p : Config} {m : ℝ} {e : Edge} (h : Support w11 p m e) :
    0 ≤ price (tape w11 p e) U11.untouched :=
  payout init11.1 validBudget11.1 (by decide +kernel) init11.2 h good11 equals11

theorem rest12 {p : Config} {m : ℝ} {e : Edge} (h : Support w12 p m e) :
    0 ≤ price (tape w12 p e) U12.remaining :=
  pack_nonneg init12.1 validBudget12.1 (by decide +kernel) init12.2 h terms12 take12

theorem free12 {p : Config} {m : ℝ} {e : Edge} (h : Support w12 p m e) :
    0 ≤ price (tape w12 p e) U12.untouched :=
  payout init12.1 validBudget12.1 (by decide +kernel) init12.2 h good12 equals12

end
end Thomson.Radix.Rest
#print axioms Thomson.Radix.Rest.free12
#print axioms Thomson.Radix.Rest.rest10

-- Begin PairModelKronSound.lean

/-! Packed rows unfold to a sparse vector of bounded degree. The price
code is the very same exact signed integer used for the measured data. -/
namespace Thomson.Radix.Kron
open Panel
set_option maxHeartbeats 1600000

theorem code_offset (r i : ℕ) (u : Vec) :
    code r (offset i u) = code r u * ((r^i:ℕ):ℤ) := by
  unfold offset
  induction u with
  | nil => simp [code]
  | cons t u ih =>
    obtain ⟨a,b⟩ := t
    simp only [List.map_cons,code,ih,pow_add,Nat.cast_mul]
    ring

theorem mass_offset (i : ℕ) (u : Vec) : mass (offset i u) = mass u := by
  unfold offset
  induction u with
  | nil => rfl
  | cons t u ih => obtain ⟨a,b⟩ := t; simp only [List.map_cons,mass,ih]

theorem mass_append (u v : Vec) : mass (u++v) = mass u + mass v := by
  induction u with
  | nil => simp [mass]
  | cons t u ih => obtain ⟨a,b⟩ := t; simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem code_append (r : ℕ) (u v : Vec) : code r (u++v) = code r u + code r v := by
  induction u with
  | nil => simp [code]
  | cons t u ih => obtain ⟨a,b⟩ := t; simp only [List.cons_append,code,ih,add_assoc]

def within (n : ℕ) (u : Vec) := ∀ t ∈ u, deg t.1 < n

theorem within_empty (n : ℕ) : within n [] := by simp [within]

theorem within_append {n : ℕ} {u v : Vec} (hu : within n u) (hv : within n v) :
    within n (u++v) := by
  intro t ht
  exact Or.elim (List.mem_append.mp ht) (hu t) (hv t)

theorem within_offset {i n : ℕ} {u : Vec} (hv : within n u) (hi : deg i ≤ 1) :
    within (n+1) (offset i u) := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  change deg (q.1 + i) < n+1
  exact lt_of_le_of_lt (degree_add _ _) (by have := hv q hq; omega)

theorem segment_correct {w b n x : Nat} (hb : b < w) (hk : fits w b n x = true) :
    within n (segment w b n x) ∧ mass (segment w b n x) ≤ n*2^b ∧
    code (2^w) (segment w b n x) = centered w b n x := by
  induction n generalizing x with
  | zero =>
    simp [fits,tile] at hk
    subst x
    simp [segment,within,mass,code,centered,tile]
  | succ n ih =>
    have ⟨hd,hm,hc⟩ := ih (fits_step hb hk).2
    rw [segment]
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simp [deg]
      · exact within_offset hd (by decide) t ht
    · have h0 : (read w b x 0).natAbs ≤ 2^b := by
        have h := read_bound hb hk (i:=0) (by omega)
        have hh : ((read w b x 0).natAbs:ℤ) ≤ ((2^b:Nat):ℤ) := by simpa using h
        exact_mod_cast hh
      rw [mass,mass_offset,Nat.add_mul,Nat.one_mul]
      omega
    · rw [code,code_offset,hc,centered_step,pow_zero,pow_one,Nat.cast_one,mul_one]

theorem plate_correct {w b n : Nat} {x : List Nat} (hb : b < w) (hk : lineOk w b n x = true) :
    within n (plate w b n x) ∧ mass (plate w b n x) ≤ n^2*2^b ∧
    code (2^w) (plate w b n x) = line w b n x := by
  induction x generalizing n with
  | nil => exact ⟨within_empty _,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => simp [lineOk] at hk
    | succ n =>
      rw [lineOk,Bool.and_eq_true] at hk
      have ⟨ha,hm,he⟩ := segment_correct hb hk.1
      have ⟨hc,hj,hv⟩ := ih hk.2
      rw [plate,Nat.add_sub_cancel]
      refine ⟨within_append ha (within_offset hc (by decide)),?_,?_⟩
      · rw [mass_append,mass_offset]
        apply le_trans (Nat.add_le_add hm hj)
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      · rw [code_append,code_offset,he,hv,line,Nat.add_sub_cancel,
          Nat.shiftLeft_eq,Nat.one_mul,pow_mul]

theorem space_correct {w b n : Nat} {x : Crop} (hb : b < w) (hk : cropOk w b n x = true) :
    within n (space w b n x) ∧ mass (space w b n x) ≤ budget n b ∧
    code (2^w) (space w b n x) = crop w b n x := by
  induction x generalizing n with
  | nil => exact ⟨within_empty _,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => simp [cropOk] at hk
    | succ n =>
      rw [cropOk,Bool.and_eq_true] at hk
      have ⟨ha,hm,he⟩ := plate_correct hb hk.1
      have ⟨hc,hj,hv⟩ := ih hk.2
      rw [space,Nat.add_sub_cancel]
      refine ⟨within_append ha (within_offset hc (by decide)),?_,?_⟩
      · rw [mass_append,mass_offset]
        apply le_trans (Nat.add_le_add hm hj)
        unfold budget
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (n^2)])
      · rw [code_append,code_offset,he,hv,crop,Nat.add_sub_cancel,
          Nat.shiftLeft_eq,Nat.one_mul,pow_mul]
end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.space_correct

-- Begin PairModelKronMul.lean

namespace Thomson.Radix.Kron
noncomputable section
set_option maxHeartbeats 1400000

def prodVec : Vec → Vec → Vec
  | [],_ => []
  | (i,c)::u,v => offset i (scale c v) ++ prodVec u v

theorem mass_scale (c : ℤ) (u : Vec) : mass (scale c u) = c.natAbs * mass u := by
  unfold scale
  induction u with
  | nil => simp [mass]
  | cons t u ih =>
    obtain ⟨a,b⟩ := t
    simp only [List.map_cons,mass,ih,Int.natAbs_mul,Nat.mul_add]

theorem code_scale (r : ℕ) (c : ℤ) (u : Vec) : code r (scale c u) = c * code r u := by
  unfold scale
  induction u with
  | nil => simp [code]
  | cons t u ih =>
    obtain ⟨a,b⟩ := t
    simp only [List.map_cons,code,ih,mul_add,mul_assoc]

theorem mass_mul (u v : Vec) : mass (prodVec u v) = mass u * mass v := by
  induction u with
  | nil => simp [prodVec,mass]
  | cons t u ih =>
    obtain ⟨a,b⟩ := t
    rw [prodVec,mass_append,mass_offset,mass_scale,ih,mass,Nat.add_mul]

theorem code_mul (r : ℕ) (u v : Vec) : code r (prodVec u v) = code r u * code r v := by
  induction u with
  | nil => simp [prodVec,code]
  | cons t u ih =>
    obtain ⟨a,b⟩ := t
    rw [prodVec,code_append,code_offset,code_scale,ih,code]
    ring

theorem within_cons {i a : ℕ} {c : ℤ} {u : Vec} (h : within (a+1) ((i,c)::u)) :
    deg i ≤ a ∧ within (a+1) u := by
  exact ⟨Nat.le_of_lt_succ (h (i,c) (by simp)),fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

theorem within_shift {i a b : ℕ} (c : ℤ) {v : Vec} (hi : deg i ≤ a)
    (hv : within (b+1) v) : within (a+b+1) (offset i (scale c v)) := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  change deg (r.1+i) < a+b+1
  exact lt_of_le_of_lt (degree_add _ _) (by have := hv r hr; omega)

theorem within_prod {u v : Vec} {a b : ℕ} (hu : within (a+1) u)
    (hv : within (b+1) v) : within (a+b+1) (prodVec u v) := by
  induction u with
  | nil => exact within_empty _
  | cons t u ih =>
    obtain ⟨i,c⟩ := t
    have ⟨hi,hg⟩ := within_cons hu
    rw [prodVec]
    exact within_append (within_shift c hi hv) (ih hg)

def mon (x y z : ℝ) (i : ℕ) := x^(i%25) * y^(i/25%25) * z^(i/625)

theorem mon_add (x y z : ℝ) {i j : ℕ} (h : deg i + deg j ≤ 24) :
    mon x y z (i+j) = mon x y z i * mon x y z j := by
  obtain ⟨h₀,h₁,h₂⟩ := split_digits h
  rw [mon,mon,mon,h₀,h₁,h₂,pow_add,pow_add,pow_add]
  ring

theorem mon_shift (x y z : ℝ) {i a b : ℕ} (c : ℤ) {v : Vec} (hi : deg i ≤ a)
    (hv : within (b+1) v) (hs : a+b ≤ 24) :
    value (mon x y z) (offset i (scale c v)) = c * mon x y z i * value (mon x y z) v := by
  induction v with
  | nil => simp [offset,scale,value]
  | cons t v ih =>
    obtain ⟨j,k⟩ := t
    have ⟨hj,hg⟩ := within_cons hv
    unfold offset scale at ih ⊢
    rw [List.map_cons,List.map_cons,value,ih hg,value,mon_add x y z (by omega : deg j + deg i ≤ 24),
      Int.cast_mul]
    ring

theorem mon_mul (x y z : ℝ) {a b : ℕ} {u v : Vec}
    (hu : within (a+1) u) (hv : within (b+1) v) (hs : a+b ≤ 24) :
    value (mon x y z) (prodVec u v) = value (mon x y z) u * value (mon x y z) v := by
  induction u with
  | nil => simp [prodVec,value]
  | cons t u ih =>
    obtain ⟨i,c⟩ := t
    have ⟨hi,hg⟩ := within_cons hu
    rw [prodVec,value_append,mon_shift x y z c hi hv hs,ih hg,value,add_mul]

def sos (w a n : ℕ) : List Crop → Vec
  | [] => []
  | t::ts => prodVec (space w a n t) (space w a n t) ++ sos w a n ts

theorem sos_ok {w a n : ℕ} {ts : List Crop} (ha : a < w) (hn : n ≤ 13)
    (hk : ts.all (cropOk w a n) = true) (x y z : ℝ) :
    within (2*(n-1)+1) (sos w a n ts) ∧ mass (sos w a n ts) ≤ ts.length * (budget n a)^2 ∧
    code (2^w) (sos w a n ts) = squares w a n ts ∧ 0 ≤ value (mon x y z) (sos w a n ts) := by
  induction ts with
  | nil => simp [sos,within,mass,squares,code,value]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at hk
    obtain ⟨hd,hm,hc⟩ := space_correct ha hk.1
    have hf : within (n-1+1) (space w a n t) := fun q hq => lt_of_lt_of_le (hd q hq) (by omega)
    have ⟨hu,hb,he,hp⟩ := ih hk.2
    rw [sos]
    refine ⟨within_append ?_ hu,?_,?_,?_⟩
    · rw [two_mul]; exact within_prod hf hf
    · rw [mass_append,mass_mul,List.length_cons,Nat.add_mul,Nat.one_mul,
        Nat.add_comm (ts.length * _) _,sq]
      rw [sq] at hb
      exact Nat.add_le_add (Nat.mul_le_mul hm hm) hb
    · rw [code_append,code_mul,hc,he,squares,sq]
    · rw [value_append,mon_mul x y z hf hf (by omega)]
      exact add_nonneg (mul_self_nonneg _) hp

theorem nonnegative {s : Plan} {xs : List Crop} {t : Crop} (h : Checked s xs t)
    (x y z : ℝ) (hw : 0 ≤ value (mon x y z) s.weight) :
    0 ≤ value (mon x y z) (space s.w s.b 25 t) := by
  obtain ⟨ha,hb,hn,hg,hk,ht,hm,hc⟩ := h
  have ⟨hu,hq,he,hp⟩ := sos_ok ha hn hk x y z
  have ⟨_,hi,hj⟩ := space_correct hb ht
  have hh : certificate (2^s.w) (prodVec s.weight (sos s.w s.a s.n xs))
      (space s.w s.b 25 t) := by
    unfold certificate
    rw [mass_mul,code_mul,he,hj]
    exact ⟨lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ hq) hi) hm,hc⟩
  have hv : within (24 - 2*(s.n-1) + 1) s.weight := by
    intro q hx
    have h := of_decide_eq_true (List.all_eq_true.mp hg q hx)
    omega
  rw [← sound hh,mon_mul x y z hv hu (by omega)]
  exact mul_nonneg hw hp
end
end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.nonnegative

-- Begin PairModelKronFold.lean

/-! The image of a packed tetrahedron is averaged over injections of
three distinct labels. Sorting powers is thus a theorem on physical
points and is never assumed for a formal polynomial in x,y,z. -/
namespace Thomson.Radix.Kron
open Thomson.PairModel Thomson.PairEdge Thomson.Radix.Mixed Finset
noncomputable section
set_option maxHeartbeats 1800000

def point (p : Config) (u : Inj 3) (i : ℕ) := mon (dt p (u 0,u 1))
    (dt p (u 0,u 2)) (dt p (u 1,u 2)) i
def atPow (p : Config) (a b c : ℕ) := orbit fun u : Inj 3 =>
    dt p (u 0,u 1)^a * dt p (u 0,u 2)^b * dt p (u 1,u 2)^c
def moment (p : Config) (i : ℕ) := atPow p (i/325) (i/25%13) (i%25)

theorem rotate12 (p : Config) (a b c : ℕ) : atPow p b a c = atPow p a b c := by
  refine Eq.trans ?_ (permutation (Equiv.swap 1 2) (fun u : Inj 3 =>
    dt p (u 0,u 1)^a * dt p (u 0,u 2)^b * dt p (u 1,u 2)^c))
  apply congrArg orbit
  funext u
  change _ = (dt p (u 0,u 2)^a * dt p (u 0,u 1)^b * dt p (u 2,u 1)^c)
  simp only [dt,dot_comm (p (u 2)) (p (u 1))]
  ring

theorem rotate23 (p : Config) (a b c : ℕ) : atPow p a c b = atPow p a b c := by
  refine Eq.trans ?_ (permutation (Equiv.swap 0 1) (fun u : Inj 3 =>
    dt p (u 0,u 1)^a * dt p (u 0,u 2)^b * dt p (u 1,u 2)^c))
  apply congrArg orbit
  funext u
  change _ = (dt p (u 1,u 0)^a * dt p (u 1,u 2)^b * dt p (u 0,u 2)^c)
  simp only [dt,dot_comm (p (u 1)) (p (u 0))]
  ring

theorem tagged (p : Config) (a b c : ℕ) (h : a+b+c ≤ 24) :
    moment p (Four.tag24 a b c) = atPow p a b c := by
  have ht (i j k : ℕ) (hj : j ≤ 12) (hk : k ≤ 24) :
      moment p ((13*i+j)*25+k) = atPow p i j k := by
    rw [moment,show ((13*i+j)*25+k)/325=i by omega,
       show ((13*i+j)*25+k)/25%13=j by omega,show ((13*i+j)*25+k)%25=k by omega]
  have h1 := rotate12 p a b c
  have h2 := rotate23 p a b c
  have h3 := (rotate12 p a c b).trans h2
  have h4 := (rotate23 p b a c).trans h1
  have h5 := (rotate23 p c a b).trans h3
  simp only [Four.tag24,asc]
  split_ifs <;> rw [ht _ _ _ (by omega) (by omega)]
  · exact h2
  · exact h3
  · exact h1
  · exact h4
  · exact h5

theorem moved (k : ℕ) (v : Vec) : tagAt k (offset 625 v) = tagAt (k+1) v := by
  simp only [offset,tagAt,List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply,show (t.1+625)%25=t.1%25 by omega,
    show (t.1+625)/25%25=t.1/25%25 by omega,show (t.1+625)/625+k=t.1/625+(k+1) by omega]

theorem Fold.eval {w b k : ℕ} {x : Crop} {v : Vec} (h : Fold w b k x v)
    (f : ℕ → ℝ) : value f v = value f (tagAt k (space w b (25-k) x)) := by
  induction h with
  | nil => rfl
  | @cons k x xs v z _ h ih =>
    rw [← Ideal.agrees_eval h.2,Four.plus,Collection.join_eval,Ideal.sorted_eval,ih,space]
    rw [show tagAt k (plate w b (25-k) x ++ offset 625 (space w b (25-k-1) xs)) =
        tagAt k (plate w b (25-k) x) ++ tagAt k (offset 625 (space w b (25-k-1) xs)) by
        simp only [tagAt,List.map_append]]
    rw [value_append,moved,show 25-k-1=25-(k+1) by omega]

theorem packed_average (p : Config) (v : Vec) (hv : within 25 v) :
    value (moment p) (tagAt 0 v) = orbit (fun u : Inj 3 => value (point p u) v) := by
  induction v with
  | nil => simp [tagAt,value,orbit]
  | cons t v ih =>
    obtain ⟨i,c⟩ := t
    have hh : deg i ≤ 24 ∧ within 25 v := within_cons hv
    unfold tagAt at ih ⊢
    rw [List.map_cons,value,Nat.add_zero,tagged p _ _ _ hh.1,ih hh.2]
    simp only [atPow,orbit,value,point,mon,sum_add_distrib,← mul_sum]
    ring

def Physical (w : Window) (g : Vec) : Prop := ∀ {p : Config} {m : ℝ} {e : Edge},
  Support w p m e → ∀ u : Inj 3, 0 ≤ value (point p u) g

theorem folded {w : Window} {p : Config} {m : ℝ} {e : Edge} (hp : Support w p m e)
    {z : Plan} {x : List Crop} {r : Crop} {v : Vec}
    (h : Checked z x r) (hf : Fold z.w z.b 0 r v) (hw : Physical w z.weight) :
    0 ≤ value (moment p) v := by
  have hh := (space_correct h.2.1 h.2.2.2.2.2.1).1
  rw [hf.eval,packed_average p _ hh]
  exact div_nonneg (sum_nonneg fun u _ => nonnegative h _ _ _ (hw hp u))
    (by positivity)

theorem ordinary (w : Window) : Physical w [(0,1)] := by
  intro p m e hp u
  norm_num [value,point,mon]

theorem minor (w : Window) : Physical w [(0,1),(2,-1)] := by
  intro p m e hp u
  have h : -1 ≤ dt p (u 0,u 1) ∧ dt p (u 0,u 1) ≤ 1 :=
    dot_bounds (hp.unit _) (hp.unit _)
  norm_num [value,point,mon]
  exact abs_le.mpr h

theorem determinant (w : Window) : Physical w [(0,1),(2,-1),(50,-1),(651,2),(1250,-1)] := by
  intro p m e hp u
  have h := physical_gram hp.unit (u 0,u 1,u 2)
  unfold PairModel.gram at h
  norm_num [value,point,mon]
  linarith only [h]

theorem capped {w : Window} (a b : ℕ) (h : w.b * b ≤ a) :
    Physical w [(0,a),(1,-(b:ℤ))] := by
  intro p m e hp u
  have h1 : dt p (u 0,u 1) ≤ (w.b:ℝ) := hp.dt_le (u.injective.ne (by decide : (0:Fin 3) ≠ 1))
  have h2 : (w.b:ℝ) * b ≤ a := by exact_mod_cast h
  norm_num [value,point,mon]
  nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg b)]

end
end Thomson.Radix.Kron
#print axioms Thomson.Radix.Kron.folded
