import BatchPairFrames
import PairModelSieveRuns
import BatchPairKron
import PairModelSieveFast

-- Begin PairModelSieveRunsSound.lean
namespace Thomson.Radix.Sieve
open Ideal Thomson.PairEdge Thomson.PairModel
noncomputable section
set_option maxHeartbeats 2000000

def squares (s : Job) : Columns → Poly
  | [] => []
  | v::vs => mul (sheet s v) (sheet s v) ++ squares s vs

theorem squares_nn (s : Job) (vs : Columns) (r : Angles) :
    0 ≤ evaluate (ev · r) (squares s vs) := by
  induction vs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [squares,eval_add,eval_mul _ _ _ (fun x y => ev_mul x y r)]
    exact add_nonneg (mul_self_nonneg _) ih

theorem cycle (p : Plane) (s : Job) : cycleSize p s = modulus p (2^s.w) := by
  simp only [cycleSize,modulus,Nat.shiftLeft_eq,Nat.one_mul,pow_mul,Nat.cast_pow]

theorem squares_correct (p : Plane) {s : Job} {vs : Columns}
    (h : sampled s vs) :
    under ((s.n-1)+(s.n-1)) (squares s vs) ∧ amount (squares s vs) ≤ margin s vs ∧
    raw p (2^s.w) (squares s vs) ≡ sumScore p s vs [ZMOD modulus p (2^s.w)] := by
  induction vs with
  | nil => simp [squares,under,amount,raw,sumScore,margin,Int.ModEq]
  | cons x xs ih =>
    obtain ⟨ha,hx⟩ := h
    rw [List.all_cons,Bool.and_eq_true] at hx
    obtain ⟨hu,hm,hc⟩ := sheet_correct p ha hx.1
    obtain ⟨ht,hv,hr⟩ := ih ⟨ha,hx.2⟩
    have hf : under (s.n-1) (sheet s x) := fun t h1 => Nat.le_sub_one_of_lt (hu t h1)
    rw [squares]
    refine ⟨under_add (under_mul hf hf) ht,?_,?_⟩
    · rw [amount_add,amount_mul,margin,List.map_cons,List.sum_cons,pow_two]
      exact Nat.add_le_add (Nat.mul_le_mul hm hm) hv
    · rw [raw_add,raw_mul,sumScore,List.map_cons,List.sum_cons,score,pow_two,cycle]
      exact ((hc.mul hc).trans (Int.mod_modEq _ _).symm).add hr

def form (s t u : Job) (a b c : Columns) :=
  squares s a ++ mul edge (squares t b) ++ mul triangle (squares u c)

theorem form_nn {p : Config} (h : OnUnitSphere p) (v : Inj 4)
    (s t u : Job) (a b c : Columns) :
    0 ≤ evaluate (ev · (angles p v)) (form s t u a b c) := by
  have he : 0 ≤ evaluate (ev · (angles p v)) edge := by
    have h1 : -1 ≤ dt p (v 0,v 1) ∧ dt p (v 0,v 1) ≤ 1 :=
      dot_bounds (h _) (h _)
    norm_num [evaluate,ev,angles,edge]
    exact abs_le.mpr h1
  have ht : 0 ≤ evaluate (ev · (angles p v)) triangle := by
    have hh := physical_gram h (v 0,v 1,v 2)
    unfold PairModel.gram at hh
    norm_num [evaluate,ev,angles,triangle]
    nlinarith only [hh]
  rw [form,eval_add,eval_add,eval_mul _ _ _ (fun x y => ev_mul x y _),
    eval_mul _ _ _ (fun x y => ev_mul x y _)]
  exact add_nonneg (add_nonneg (squares_nn _ _ _) (mul_nonneg he (squares_nn _ _ _)))
    (mul_nonneg ht (squares_nn _ _ _))

end
end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.form_nn
#print axioms Thomson.Radix.Sieve.squares_correct

-- Begin PairModelSieveSums.lean

/-! Physical target for a six-variable subgroup residual. Each stream of
square columns may be checked separately. Only their whole sum is
identified with the prescribed polynomial. -/
namespace Thomson.Radix.Sieve
open Ideal Thomson.PairEdge Thomson.PairModel
noncomputable section
set_option maxHeartbeats 2500000

theorem edge_degree : under 2 edge := by
  intro x hx
  simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> decide
theorem triangle_degree : under 3 triangle := by
  intro x hx
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

structure Bundle (h : Atlas) (w : ℕ) (s : Job) (c : Columns) (k : Plane → ℤ) (m : ℕ) : Prop where
  width : s.w = w
  valid : sampled s c
  limit : margin s c ≤ m
  score : ∀ p, Member h p → sumScore p s c ≡ k p [ZMOD modulus p (2^w)]

theorem bundle_data {a : Atlas} {w : ℕ} {s : Job} {c : Columns} {k : Plane → ℤ} {m : ℕ}
    (h : Bundle a w s c k m) (p : Plane) (hp : Member a p) :
    under ((s.n-1)+(s.n-1)) (squares s c) ∧
    amount (squares s c) ≤ m ∧ raw p (2^w) (squares s c) ≡ k p [ZMOD modulus p (2^w)] := by
  obtain ⟨h₁,h₂,h₃⟩ := squares_correct p h.valid
  rw [h.width] at h₃
  exact ⟨h₁,h₂.trans h.limit,h₃.trans (h.score p hp)⟩

theorem nonnegative {h : Atlas} (hh : approved h = true)
    {s t u : Job} {a b c : Columns} {w x y z : ℕ} {r i j : Plane → ℤ}
    {v : Poly}
    (ha : Bundle h w s a r x) (hb : Bundle h w t b i y) (hc : Bundle h w u c j z)
    (hd : s.n ≤ 9 ∧ t.n ≤ 8 ∧ u.n ≤ 7) (hv : under 16 v)
    (hm : x + amount edge*y + amount triangle*z + amount v + 1 < 2^w)
    (hk : ∀ f, Member h f → 0 < f.q ∧
        r f + raw f (2^w) edge * i f + raw f (2^w) triangle * j f ≡
        raw f (2^w) v [ZMOD modulus f (2^w)])
    {p : Config} (hs : OnUnitSphere p) (l : Inj 4) :
    0 ≤ evaluate (ev · (angles p l)) v := by
  obtain ⟨hd₁,hx,_⟩ := bundle_data ha h.a (.inl rfl)
  obtain ⟨hd₂,hy,_⟩ := bundle_data hb h.a (.inl rfl)
  obtain ⟨hd₃,hz,_⟩ := bundle_data hc h.a (.inl rfl)
  have hbound : under 16 (form s t u a b c) := by
    apply under_add
    · apply under_add
      · intro z hz'; exact (hd₁ z hz').trans (by omega)
      · intro z hz'; exact (under_mul edge_degree hd₂ z hz').trans (by omega)
    · intro z hz'; exact (under_mul triangle_degree hd₃ z hz').trans (by omega)
  have hmass : amount (form s t u a b c) + amount v + 1 < 2^w := by
    rw [form,amount_add,amount_add,amount_mul,amount_mul]
    apply lt_of_le_of_lt _ hm
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx
      (Nat.mul_le_mul_left _ hy)) (Nat.mul_le_mul_left _ hz)) le_rfl) le_rfl
  have hraw : ∀ f, Member h f → 0 < f.q ∧
      raw f (2^w) (form s t u a b c) ≡ raw f (2^w) v [ZMOD modulus f (2^w)] := by
    intro f hf
    obtain ⟨hF,hV⟩ := hk f hf
    refine ⟨hF,?_⟩
    rw [form,raw_add,raw_add,raw_mul,raw_mul]
    exact (((bundle_data ha f hf).2.2.add ((bundle_data hb f hf).2.2.mul_left _)).add
      ((bundle_data hc f hf).2.2.mul_left _)).trans hV
  rw [← recover hh _ _ hbound hv hmass hraw (angles p l)]
  exact form_nn hs l s t u a b c

end
end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.nonnegative

-- Begin PairModelSieveFastSound.lean

namespace Thomson.Radix.Sieve
set_option maxHeartbeats 1200000

theorem split_sum (p : Plane) (s : Job) (f : Patch → Bool) (x : Sheet) :
    amountSheet p s (x.filter f) + amountSheet p s (x.filter fun t => !(f t)) =
      amountSheet p s x := by
  induction x with
  | nil => simp [amountSheet]
  | cons t x ih =>
    unfold amountSheet at *
    cases h : f t <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons] <;> rw [← ih] <;> ring

theorem route_ok (p : Plane) (s : Job) (n lo m : ℕ) (x : Sheet)
    (hx : ∀ t ∈ x, lo ≤ address p t.1) :
    route p s n lo m x * (2:ℤ)^(s.w*lo) = amountSheet p s x := by
  induction n generalizing lo m x with
  | zero =>
    rw [route,amountSheet,← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply,partialShift,Int.shiftLeft_eq,shift,
      Nat.shiftLeft_eq,Nat.one_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_assoc,← pow_add,← Nat.mul_add,Nat.sub_add_cancel (hx t ht)]
  | succ n ih =>
    let f := fun t : Patch => decide (address p t.1 < lo + m)
    have ha : ∀ t ∈ x.filter f, lo ≤ address p t.1 :=
      fun t ht => hx t (List.mem_filter.mp ht).1
    have hb : ∀ t ∈ x.filter (fun t => !(f t)), lo + m ≤ address p t.1 := by
      intro t ht
      have ht' := (List.mem_filter.mp ht).2
      simpa [f] using ht'
    rw [route]
    dsimp only
    rw [add_mul,ih lo (m/2) _ ha,Int.shiftLeft_eq,mul_assoc,← pow_add,
      ← Nat.mul_add,add_comm m lo,ih _ (m/2) _ hb,split_sum p s f]

theorem fast_ok (p : Plane) (s : Job) (x : Sheet) : fast p s x = score p s x := by
  have h := route_ok p s 5 0 ((p.q+1)/2) x (fun t _ => Nat.zero_le _)
  simp only [mul_zero,pow_zero,mul_one] at h
  rw [fast,score,h]
end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.fast_ok
