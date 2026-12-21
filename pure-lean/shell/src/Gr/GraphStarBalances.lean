import GraphStarMerge

-- begin GraphStarQuote
section
/- Convert each already verified Laurent witness to an arm in the *same*
   signed combination as the PSD, harmonic and objective rows. The constant
   term belongs to slot 0, and all 55 pairs use the same nine-slot format. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def atChord (a : Fact) (k : ℕ) :=
  if k = 1 then 0 else 1 + 9*(11*a.i.val+a.j.val) + (k-1)

def entries (a : Fact) (i : ℕ) : List ℤ → Vec
  | [] => []
  | b::bs => (atChord a i,b) :: entries a (i+1) bs

def quotes : List Fact → List Laurent725.Pair → List Arm
  | a::_::fs,c::cs => (c.den.toNat,entries a 0 c.a)::quotes fs cs
  | _,_ => []

def represents (p : Config) (x : ℕ → ℝ) (fs : List Fact) : Prop :=
  ∀ a ∈ fs, ∀ i < 10, x (atChord a i) = ChordPrice.distance p a ^ i / ChordPrice.distance p a

def samePower (a : Fact) (i : ℕ) : Slot → Bool
  | .bounded _ => false
  | .chord b _ _ _ k => decide (a.i = b.i ∧ a.j = b.j ∧ k = i-1)

def ready (t : Scale) (fs : List Fact) :=
  fs.all fun a => decide (a.i ≠ a.j) && (List.range 10).all fun i =>
    if i = 1 then true else samePower a i (t.coord (9*(11*a.i.val+a.j.val) + (i-1)))

theorem ready_sound {t : Scale} {p : Config} (hp : physical p Face725)
    (n : ℕ → Dir) {fs : List Fact} (h : ready t fs = true) :
    represents p (applySlot t p n) fs := by
  intro a ha i hi
  have ha' := List.all_eq_true.mp h a ha
  rw [Bool.and_eq_true] at ha'
  obtain ⟨ne,hh⟩ := ha'
  have hpos : 0 < ChordPrice.distance p a := (normalized hp (of_decide_eq_true ne)).1
  have hw := List.all_eq_true.mp hh i (List.mem_range.mpr hi)
  by_cases e : i = 1
  · simp only [e,atChord,if_true,applySlot,pow_one,div_self hpos.ne']
  simp only [if_neg e] at hw
  rw [atChord,if_neg e,add_assoc,Nat.one_add,applySlot]
  cases hv : t.coord (9*(11*a.i.val+a.j.val) + (i-1)) with
  | bounded v => simp [hv,samePower] at hw
  | chord b f l u k =>
    rw [hv] at hw
    obtain ⟨ei,ej,ek⟩ := of_decide_eq_true (show decide (a.i = b.i ∧ a.j = b.j ∧ k = i-1) = true from hw)
    have hd : ChordPrice.distance p b = ChordPrice.distance p a := by
      simp only [ChordPrice.distance,ei,ej]
    rw [Slot.atPoint,hd,ek]
    cases i with
    | zero => simp
    | succ j =>
      have hj : j ≠ 0 := by omega
      rw [Nat.succ_sub_one,if_neg hj,pow_succ,mul_div_cancel_right₀ _ hpos.ne']

theorem entry_sum {a : Fact} {x : ℕ → ℝ} {y : ℝ}
    (hx : ∀ j < 10, x (atChord a j) = y ^ j / y)
    (i : ℕ) (cs : List ℤ) (hi : i + cs.length ≤ 10) :
    Thomson.Radix.value x (entries a i cs) = y ^ i / y * Laurent725.eval y cs := by
  induction cs generalizing i with
  | nil => simp [Thomson.Radix.value,entries,Laurent725.eval]
  | cons c cs ih =>
    rw [List.length_cons] at hi
    rw [entries,Thomson.Radix.value,hx _ (by omega),ih _ (by omega),Laurent725.eval,pow_succ]
    ring

theorem paid_as_arms {p : Config} {x : ℕ → ℝ} {fs : List Fact} {cs : List Laurent725.Pair}
    (hx : represents p x fs) (ht : cs.all Laurent725.pass = true) :
    ChordPrice.paid p fs cs = total x (quotes fs cs) := by
  induction cs generalizing fs with
  | nil => cases fs with
    | nil => rfl
    | cons a fs => cases fs <;> rfl
  | cons c cs ih =>
    cases fs with
    | nil => rfl
    | cons a fs =>
      cases fs with
      | nil => rfl
      | cons b fs =>
        rw [List.all_cons,Bool.and_eq_true] at ht
        have hc := ht.1
        simp only [Laurent725.pass,Bool.and_eq_true,decide_eq_true_eq] at hc
        have g := hc.1
        have hz : (c.den.toNat:ℝ) = (c.den:ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg g.1.le
        have ht' : represents p x fs := by
          intro f hf
          exact hx f (List.mem_cons_of_mem a (List.mem_cons_of_mem b hf))
        rw [ChordPrice.paid,quotes,total,ih ht' ht.2]
        congr 1
        change Laurent725.price c _ =
          Thomson.Radix.value x (entries a 0 c.a) / (c.den.toNat:ℝ)
        rw [entry_sum (hx a List.mem_cons_self) _ _ (by rw [g.2.2.2]),hz,
          Laurent725.price,pow_zero]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring

theorem order {k : ℕ} {i : ℕ} {r : Array725.Line}
    (q : r.k = k) (hi : r.i = i) {x : ℕ → ℝ} {p : Config}
    (hx : represents p x (Input725.source k).domain) :
    ChordPrice.paid p (Input725.source k).domain r.ps =
      total x (quotes (Input725.source k).domain r.ps) ∧
    Array725.spans[k]? = some (r.ps.map Array725.spanOf) ∧
    (Thomson.Price725.records[i]?).map Thomson.Price725.Row.ps =
      some (r.ps.map Laurent725.Pair.given) :=
  ⟨paid_as_arms hx r.tested, q ▸ r.same, hi ▸ r.matched⟩

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.order
end

-- begin GraphStarAim
section
/- Charge the objective in the same Laurent coordinates as the 55 signed
   prices. No edge is registered twice and the Farkas objective is zero. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Radix Thomson.Radix.Collection Thomson.Price725
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option Elab.async false

def pairSlot (i j : Vertex) (k : ℕ) := 1 + 9*(11*i.val+j.val) + (k-1)

def keyed (fs : List Fact) : Prop :=
  ∀ i j : Vertex, i < j → ∃ a ∈ fs, a.i = i ∧ a.j = j

def rooted (p : Config) (x : ℕ → ℝ) :=
  ∀ i j : Vertex, i < j → ∀ k < 10, k ≠ 1 →
    x (pairSlot i j k) = W p i j ^ k / W p i j

theorem rooted_slots {p : Config} {fs : List Fact} {x : ℕ → ℝ}
    (hx : represents p x fs) (hf : keyed fs) : rooted p x := by
  intro i j hij k hk hk'
  obtain ⟨a,ha,rfl,rfl⟩ := hf i j hij
  have h := hx _ ha k hk
  rw [atChord,if_neg hk'] at h
  exact h

theorem siteDot {p : Config} (hp : physical p Face725)
    {x : ℕ → ℝ} (hx : rooted p x) (i j : Vertex) (h : i < j) :
    2 * dot (p i) (p j) = 2 - x (pairSlot i j 3) := by
  rw [hx i j h 3 (by decide) (by decide),pow_succ,mul_div_cancel_right₀ _ (normalized hp h.ne).1.ne',
    W,Real.sq_sqrt (sqDistance_nonneg _ _),sqDistance_eq_two_sub_dot (hp.1 _) (hp.1 _)]
  ring

def inverseVec (v : ℤ) : Vec :=
  (List.finRange 11).flatMap fun i => (List.finRange 11).flatMap fun j =>
    if i < j then [(pairSlot i j 0,v)] else []

theorem eval_app (x : ℕ → ℝ) (v u : Vec) :
    Thomson.Radix.value x (v++u) = Thomson.Radix.value x v + Thomson.Radix.value x u := by
  induction v with
  | nil => rw [List.nil_append,Thomson.Radix.value,zero_add]
  | cons a v ih =>
    obtain ⟨k,c⟩ := a
    rw [List.cons_append,Thomson.Radix.value,ih,Thomson.Radix.value,add_assoc]

theorem vector_sum {α : Type} (x : ℕ → ℝ) (l : List α) (c : α → Vec) :
    Thomson.Radix.value x (l.flatMap c) = (l.map fun i => Thomson.Radix.value x (c i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,eval_app,ih,List.map_cons,List.sum_cons]

theorem eval_inverse {p : Config} {x : ℕ → ℝ} (hx : rooted p x) (v : ℤ) :
    Thomson.Radix.value x (inverseVec v) = (v:ℝ) * energy p := by
  unfold inverseVec energy
  rw [vector_sum]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,vector_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i < j
  · rw [if_pos h,if_pos h,Thomson.Radix.value,hx _ _ h 0 (by decide) (by decide),
      pow_zero,Thomson.Radix.value,add_zero]
    rfl
  · simp only [if_neg h,Thomson.Radix.value,mul_zero]

def signedAim (r : Thomson.Price725.Row) : Arm :=
  if r.role = 0 then (1,inverseVec (-Thomson.Price725.unit))
  else if r.role = 1 then (1,[])
  else
    let u := Thomson.Price725.unit * direction r
    (2,[(0,-2*u),(pairSlot (site r.i) (site r.j) 3,u)])

theorem aim_read {p : Config} (hp : physical p Face725)
    {x : ℕ → ℝ} (hx : rooted p x) (one : x 0 = 1) (r : Thomson.Price725.Row)
    (ord : r.role ≠ 0 → r.role ≠ 1 → site r.i < site r.j) :
    Thomson.Radix.Collection.price x (signedAim r) = -((Thomson.Price725.unit:ℝ)*objective r p) := by
  by_cases e : r.role = 0
  · simp only [signedAim,objective,if_pos e,Thomson.Radix.Collection.price,eval_inverse hx,Int.cast_neg,
      Nat.cast_one,div_one,neg_mul]
  by_cases f : r.role = 1
  · simp [signedAim,objective,f,Thomson.Radix.Collection.price,Thomson.Radix.value]
  have h := siteDot hp hx _ _ (ord e f)
  simp only [signedAim,objective,if_neg e,if_neg f,Thomson.Radix.Collection.price,Thomson.Radix.value,one]
  push_cast
  rw [show x (pairSlot (site r.i) (site r.j) 3) = 2 - 2*dot (p (site r.i)) (p (site r.j)) by
    linarith only [h]]
  ring

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.aim_read
end

-- begin GraphStarSort
section
/- Compute a balanced sparse sum.  No condition on ordering, multiplicity
   or the fuel is used for correctness.  Unmerged entries at the end of a
   pass are all kept.  The last step avoids a second absolute value charge
   for coefficients which cancel exactly. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option Elab.async false

def roundPairs : List Vec → List Vec
  | [] => []
  | [a] => [a]
  | a::b::xs => Collection.join 16384 a b :: roundPairs xs

def addAll : ℕ → List Vec → Vec
  | 0,xs => xs.flatten
  | _+1,[] => []
  | _+1,[a] => a
  | k+1,a::b::xs => addAll k (roundPairs (a::b::xs))

def onePass (v : Vec) := addAll 32 (v.map fun t => [t])

def itemVec (den : ℕ) (a : Arm) := onePass (merge den [a])
def complete (den : ℕ) (xs : List Arm) := addAll 32 (xs.map (itemVec den))

theorem flat_val (x : ℕ → ℝ) (v : List Vec) :
    Radix.value x v.flatten = (v.map (Radix.value x)).sum := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.flatten_cons,value_append,ih,List.map_cons,List.sum_cons]

theorem round_val (x : ℕ → ℝ) (v : List Vec) :
    ((roundPairs v).map (Radix.value x)).sum = (v.map (Radix.value x)).sum := by
  induction v using roundPairs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b xs ih =>
    rw [roundPairs,List.map_cons,List.sum_cons,join_eval,ih]
    simp only [List.map_cons,List.sum_cons,add_assoc]

theorem balanced (x : ℕ → ℝ) (k : ℕ) (v : List Vec) :
    Radix.value x (addAll k v) = (v.map (Radix.value x)).sum := by
  induction k generalizing v with
  | zero => exact flat_val _ _
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons a v =>
      cases v with
      | nil => simp only [addAll,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      | cons b v => rw [addAll,ih,round_val]

theorem one_val (x : ℕ → ℝ) (v : Vec) :
    Radix.value x (onePass v) = Radix.value x v := by
  rw [onePass,balanced,←flat_val]
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,b⟩ := a
    rw [List.map_cons,List.flatten_cons,List.singleton_append,Radix.value,ih,Radix.value]

theorem complete_val (x : ℕ → ℝ) (den : ℕ) (v : List Arm) (h : v.all (per den) = true) :
    Radix.value x (complete den v) = (den:ℝ) * Collection.total x v := by
  rw [complete,balanced]
  induction v with
  | nil => simp [Collection.total]
  | cons a v ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hp : [a].all (per den) = true := by simp [h.1]
    rw [List.map_cons,List.map_cons,List.sum_cons,itemVec,one_val,merge_eval _ _ _ hp,ih h.2]
    simp only [Collection.total,add_zero,mul_add]

def testAll (d : Packet) (t : Scale) (den : ℕ) (rows : List Arm) : Bool :=
  let v := complete den rows
  decide (0 < den) && rows.all (per den) && available d t v && decide (debit t v ≤ 0)

theorem all_ok {p : Config} {d : Packet} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (t : Scale) {den : ℕ} {rows : List Arm} (h : testAll d t den rows = true) :
    Collection.total (applySlot t p n) rows ≤ 0 := by
  simp only [testAll,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := debit_bound hp hn hd t (complete den rows) h.1.2
  rw [complete_val _ _ _ h.1.1.2] at e
  have h0 := e.trans (show (debit t (complete den rows):ℝ) ≤ 0 by exact_mod_cast h.2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h.1.1.1 : (0:ℝ) < den)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr t.positive : (0:ℝ) < t.width)
  rw [mul_zero,zero_mul]
  exact h0

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.all_ok
end
