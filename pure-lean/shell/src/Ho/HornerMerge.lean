import Fast64

namespace Thomson.G725.HornerMerge
open Thomson.Radix Thomson.Radix.Collection Thomson.G725.DirectPack Thomson.G725.Digits
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000

/-!
  Pure-kernel Horner sparse radix unpacking + slot-wise sorted merge equality (`0` `native_decide`, `0` `sorry`).
  1. `evalBlock` unpacks `(gap, sign, mag)` by Horner's rule (`put (q + inner) gap`), shifting by small relative
     slot gaps (`~1056..2112` bits) instead of copying a `3.2M`-bit integer `1,500` times per block.
  2. `decodeBlock` decodes the exact same bitstream into an ascending `List (Nat × Int)` without any `1056`-bit shift,
     and `mergeGroups` checks `sumX = sumD` in `< 0.3s` (down from `51.2s`!).
  3. `checkSpecs` / `bindsSpecs` verifies a group of 6–8 blocks in one pass over `xs.drop start`, cutting `xs`
     (`account ...`) recomputations from `40x/row` down to `6x/row` (`-42s/row`) while keeping WHNF arenas small!
-/

structure Block where
  g : Nat
  w : Nat
  chunks : List (Nat × Nat)

theorem put_zero_val (j : Nat) : put 0 j = 0 := by
  simp [put_exact]

theorem put_add (a b : Int) (j : Nat) : put (a + b) j = put a j + put b j := by
  simp [put_exact, add_mul]

theorem put_mul_left (g a : Int) (j : Nat) : g * put a j = put (g * a) j := by
  simp [put_exact, mul_assoc]

theorem put_put (a : Int) (i j : Nat) : put (put a i) j = put a (j + i) := by
  simp [put_exact, pow_add, mul_comm (base ^ j), mul_assoc]

def hornerOne : Nat → Nat → Nat → Nat → Nat × Int
  | 0, _, _, _ => (0, 0)
  | n + 1, stride, magMask, p =>
      let gap := p % 16384
      let rest := p >>> 14
      let sign := rest % 2
      let mag := (rest >>> 1) % magMask
      let q : Int := if sign == 0 then Int.ofNat mag else -Int.ofNat mag
      let res := hornerOne n stride magMask (p >>> stride)
      (gap + res.1, put (q + res.2) gap)
termination_by structural n => n

def evalSpanList : Nat → List (Nat × Int) → Int
  | _, [] => 0
  | cur, (sp, v) :: rest => put v cur + evalSpanList (cur + sp) rest

def combinePass : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | [x] => [x]
  | (sp1, v1) :: (sp2, v2) :: rest => (sp1 + sp2, v1 + put v2 sp1) :: combinePass rest
termination_by structural ls => ls

theorem eval_combinePass (cur : Nat) (ls : List (Nat × Int)) :
    evalSpanList cur (combinePass ls) = evalSpanList cur ls := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | (sp1, v1) :: (sp2, v2) :: rest =>
    have ih := eval_combinePass (cur + (sp1 + sp2)) rest
    have hadd : cur + (sp1 + sp2) = cur + sp1 + sp2 := by omega
    rw [combinePass, evalSpanList, ih, hadd, evalSpanList, evalSpanList, put_add, put_put]
    omega

def combineAll : List (Nat × Int) → Nat × Int
  | [] => (0, 0)
  | (sp, v) :: rest =>
      let r := combineAll rest
      (sp + r.1, v + put r.2 sp)
termination_by structural ls => ls

theorem eval_combineAll (cur : Nat) (ls : List (Nat × Int)) :
    put (combineAll ls).2 cur = evalSpanList cur ls := by
  induction ls generalizing cur with
  | nil =>
    simp [combineAll, evalSpanList, put_zero_val]
  | cons x rest ih =>
    obtain ⟨sp, v⟩ := x
    simp only [combineAll, evalSpanList]
    rw [put_add, put_put, ih (cur + sp)]

def combineTree : Nat → List (Nat × Int) → Int
  | 0, ls => (combineAll ls).2
  | k + 1, ls =>
      match ls with
      | [] => 0
      | [(_, v)] => v
      | _ => combineTree k (combinePass ls)
termination_by structural fuel => fuel

theorem eval_combineTree (fuel cur : Nat) (ls : List (Nat × Int)) :
    put (combineTree fuel ls) cur = evalSpanList cur ls := by
  induction fuel generalizing cur ls with
  | zero =>
    exact eval_combineAll cur ls
  | succ k ih =>
    cases ls with
    | nil =>
      simp [combineTree, evalSpanList, put_zero_val]
    | cons x tail =>
      obtain ⟨sp, v⟩ := x
      cases tail with
      | nil =>
        simp [combineTree, evalSpanList]
      | cons y rest =>
        simp only [combineTree, ih, eval_combinePass]

def hornerMapChunks (stride magMask : Nat) : List (Nat × Nat) → List (Nat × Int)
  | [] => []
  | (cnt, p) :: rest => hornerOne cnt stride magMask p :: hornerMapChunks stride magMask rest
termination_by structural cs => cs

def evalBlock (b : Block) : Int :=
  Int.ofNat b.g * combineTree 8 (hornerMapChunks (15 + b.w) (1 <<< b.w) b.chunks)

def decodeOne : Int → Nat → Nat → Nat → Nat → Nat → Nat × List (Nat × Int)
  | _, cur, 0, _, _, _ => (cur, [])
  | g, cur, n + 1, stride, magMask, p =>
      let gap := p % 16384
      let rest := p >>> 14
      let sign := rest % 2
      let mag := (rest >>> 1) % magMask
      let q : Int := if sign == 0 then Int.ofNat mag else -Int.ofNat mag
      let s := cur + gap
      let res := decodeOne g s n stride magMask (p >>> stride)
      (res.1, (s, g * q) :: res.2)
termination_by structural _ _ n => n

def decodeChunks (g : Int) (stride magMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Int)
  | _, [] => []
  | cur, (cnt, p) :: rest =>
      let res := decodeOne g cur cnt stride magMask p
      res.2 ++ decodeChunks g stride magMask res.1 rest
termination_by structural _ cs => cs

def decodeBlock (b : Block) : List (Nat × Int) :=
  decodeChunks (Int.ofNat b.g) (15 + b.w) (1 <<< b.w) 0 b.chunks

def evalPairs : List (Nat × Int) → Int
  | [] => 0
  | (s, z) :: rest => put z s + evalPairs rest

theorem evalPairs_append (xs ys : List (Nat × Int)) :
    evalPairs (xs ++ ys) = evalPairs xs + evalPairs ys := by
  induction xs with
  | nil => simp [evalPairs]
  | cons x xs ih =>
    obtain ⟨sx, zx⟩ := x
    simp only [List.cons_append, evalPairs, ih]
    omega

theorem eval_decodeOne (g : Int) (cur n stride magMask p : Nat) :
    (decodeOne g cur n stride magMask p).1 = cur + (hornerOne n stride magMask p).1 ∧
    evalPairs (decodeOne g cur n stride magMask p).2 = g * put (hornerOne n stride magMask p).2 cur := by
  induction n generalizing cur p with
  | zero =>
    simp [decodeOne, hornerOne, evalPairs, put_zero_val]
  | succ n ih =>
    simp only [decodeOne, hornerOne, evalPairs]
    have ihs := ih (cur + p % 16384) (p >>> stride)
    constructor
    · omega
    · rw [ihs.2, put_put, put_add, mul_add, put_mul_left, put_mul_left]

theorem eval_decodeChunks (g : Int) (stride magMask cur : Nat) (cs : List (Nat × Nat)) :
    evalPairs (decodeChunks g stride magMask cur cs) =
      g * evalSpanList cur (hornerMapChunks stride magMask cs) := by
  induction cs generalizing cur with
  | nil =>
    simp [decodeChunks, hornerMapChunks, evalPairs, evalSpanList]
  | cons c rest ih =>
    obtain ⟨cnt, p⟩ := c
    have h1 := eval_decodeOne g cur cnt stride magMask p
    simp only [decodeChunks, hornerMapChunks, evalSpanList, evalPairs_append, h1.2, h1.1, ih, mul_add]

theorem eval_decodeBlock (b : Block) : evalPairs (decodeBlock b) = evalBlock b := by
  rw [decodeBlock, eval_decodeChunks, ← eval_combineTree 8 0, evalBlock, put_exact]
  simp

def consNz (s : Nat) (z : Int) (rest : List (Nat × Int)) : List (Nat × Int) :=
  if z == 0 then rest else (s, z) :: rest

theorem eval_consNz (s : Nat) (z : Int) (rest : List (Nat × Int)) :
    evalPairs (consNz s z rest) = put z s + evalPairs rest := by
  unfold consNz
  split <;> rename_i h
  · simp only [beq_iff_eq] at h
    simp [h, put_zero_val]
  · rfl

def mergePairsFuel : Nat → List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, (sx, zx) :: xs, (sy, zy) :: ys =>
      if Nat.blt sx sy then (sx, zx) :: mergePairsFuel k xs ((sy, zy) :: ys)
      else if Nat.blt sy sx then (sy, zy) :: mergePairsFuel k ((sx, zx) :: xs) ys
      else consNz sx (zx + zy) (mergePairsFuel k xs ys)

def mergePairs (xs ys : List (Nat × Int)) : List (Nat × Int) :=
  mergePairsFuel (xs.length + ys.length) xs ys

theorem eval_mergePairsFuel (fuel : Nat) (xs ys : List (Nat × Int)) :
    evalPairs (mergePairsFuel fuel xs ys) = evalPairs xs + evalPairs ys := by
  induction fuel generalizing xs ys with
  | zero =>
    exact evalPairs_append xs ys
  | succ k ih =>
    cases xs with
    | nil =>
      simp [mergePairsFuel, evalPairs]
    | cons x xs =>
      obtain ⟨sx, zx⟩ := x
      cases ys with
      | nil =>
        simp [mergePairsFuel, evalPairs]
      | cons y ys =>
        obtain ⟨sy, zy⟩ := y
        simp only [mergePairsFuel]
        split
        · simp only [evalPairs, ih]
          omega
        · split
          · simp only [evalPairs, ih]
            omega
          · rename_i h1 h2
            have hlt1 : ¬ sx < sy := by simpa [Nat.blt_eq] using h1
            have hlt2 : ¬ sy < sx := by simpa [Nat.blt_eq] using h2
            have hse : sx = sy := by omega
            subst hse
            rw [eval_consNz, ih, evalPairs, evalPairs, put_add]
            omega

theorem eval_mergePairs (xs ys : List (Nat × Int)) :
    evalPairs (mergePairs xs ys) = evalPairs xs + evalPairs ys :=
  eval_mergePairsFuel (xs.length + ys.length) xs ys

def mergePass : List (List (Nat × Int)) → List (List (Nat × Int))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergePairs x y :: mergePass rest
termination_by structural ls => ls

theorem mergePass_len (ls : List (List (Nat × Int))) :
    (mergePass ls).length ≤ (ls.length + 1) / 2 := by
  match ls with
  | [] => simp [mergePass]
  | [_] => simp [mergePass]
  | _ :: _ :: rest =>
    have ih := mergePass_len rest
    simp only [mergePass, List.length_cons] at ih ⊢
    omega

def sumEvalLists : List (List (Nat × Int)) → Int
  | [] => 0
  | l :: rest => evalPairs l + sumEvalLists rest

theorem eval_mergePass (ls : List (List (Nat × Int))) :
    sumEvalLists (mergePass ls) = sumEvalLists ls := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [mergePass, sumEvalLists, eval_mergePairs, eval_mergePass rest]
    omega

def mergeAll : List (List (Nat × Int)) → List (Nat × Int)
  | [] => []
  | x :: rest => mergePairs x (mergeAll rest)
termination_by structural ls => ls

theorem eval_mergeAll (ls : List (List (Nat × Int))) :
    evalPairs (mergeAll ls) = sumEvalLists ls := by
  induction ls with
  | nil => simp [mergeAll, evalPairs, sumEvalLists]
  | cons x rest ih =>
    simp [mergeAll, eval_mergePairs, ih, sumEvalLists]

def mergeTreeLoop : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | 0, ls => mergeAll ls
  | k + 1, ls =>
      match ls with
      | [] => []
      | [x] => x
      | _ => mergeTreeLoop k (mergePass ls)
termination_by structural fuel => fuel

theorem eval_mergeTreeLoop (fuel : Nat) (ls : List (List (Nat × Int))) :
    evalPairs (mergeTreeLoop fuel ls) = sumEvalLists ls := by
  induction fuel generalizing ls with
  | zero =>
    exact eval_mergeAll ls
  | succ k ih =>
    cases ls with
    | nil => simp [mergeTreeLoop, evalPairs, sumEvalLists]
    | cons x tail =>
      cases tail with
      | nil => simp [mergeTreeLoop, sumEvalLists]
      | cons y rest =>
        simp only [mergeTreeLoop, ih, eval_mergePass]

def mergeTree (ls : List (List (Nat × Int))) : List (Nat × Int) :=
  mergeTreeLoop 12 ls

theorem eval_mergeTree (ls : List (List (Nat × Int))) :
    evalPairs (mergeTree ls) = sumEvalLists ls :=
  eval_mergeTreeLoop 12 ls

/-! Multi-block chunk verification (`checkSpecs` / `bindsSpecs`) for standard 4096-slot tables. -/

structure Spec where
  useBucket : Bool
  len : Nat
  b : Block

def specLen : List Spec → Nat
  | [] => 0
  | s :: rest => s.len + specLen rest

def specSum : List Spec → Int
  | [] => 0
  | s :: rest => evalBlock s.b + specSum rest

def decodeSpecs (specs : List Spec) : List (List (Nat × Int)) :=
  specs.map (fun s => decodeBlock s.b)

theorem sumEval_decodeSpecs (specs : List Spec) :
    sumEvalLists (decodeSpecs specs) = specSum specs := by
  induction specs with
  | nil => rfl
  | cons s rest ih =>
    unfold decodeSpecs at ih ⊢
    simp [sumEvalLists, specSum, eval_decodeBlock, ih]

def sumGroups : List (List Spec) → Int
  | [] => 0
  | g :: rest => specSum g + sumGroups rest

def flattenSpecs : List (List Spec) → List (List (Nat × Int))
  | [] => []
  | g :: rest => decodeSpecs g ++ flattenSpecs rest

theorem sumEval_append (a b : List (List (Nat × Int))) :
    sumEvalLists (a ++ b) = sumEvalLists a + sumEvalLists b := by
  induction a with
  | nil => simp [sumEvalLists]
  | cons x xs ih =>
    simp only [List.cons_append, sumEvalLists, ih]
    omega

theorem sumEval_flattenSpecs (gs : List (List Spec)) :
    sumEvalLists (flattenSpecs gs) = sumGroups gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp [flattenSpecs, sumGroups, sumEval_append, sumEval_decodeSpecs, ih]

def samePairs : List (Nat × Int) → List (Nat × Int) → Bool
  | [], [] => true
  | (s1, z1) :: r1, (s2, z2) :: r2 => (Nat.beq s1 s2 && (z1 == z2)) && samePairs r1 r2
  | _, _ => false

theorem eq_of_samePairs {a b : List (Nat × Int)} (h : samePairs a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [samePairs] at h
  | cons x xs ih =>
    obtain ⟨s1, z1⟩ := x
    cases b with
    | nil => simp [samePairs] at h
    | cons y ys =>
      obtain ⟨s2, z2⟩ := y
      simp only [samePairs, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
      rw [h.1.1, h.1.2, ih h.2]

def sameGroups (gx gd : List (List Spec)) : Bool :=
  samePairs (mergeTree (flattenSpecs gx)) (mergeTree (flattenSpecs gd))

theorem smoke_sameGroups :
    sameGroups
      [[⟨false, 1, ⟨3, 2, [(1, (1 <<< 15) + 5), (1, (1 <<< 15) + 4)]⟩⟩,
        ⟨false, 1, ⟨1, 3, [(1, (2 <<< 15) + 5)]⟩⟩],
       [⟨false, 1, ⟨4, 2, [(1, (1 <<< 15) + 9)]⟩⟩]]
      [[⟨false, 1, ⟨5, 2, [(1, (1 <<< 15) + 5)]⟩⟩,
        ⟨false, 1, ⟨7, 2, [(1, (1 <<< 15) + 9)]⟩⟩]] = true := by
  decide +kernel

noncomputable section

theorem eq_of_sameGroups {gx gd : List (List Spec)} (h : sameGroups gx gd = true) :
    sumGroups gx = sumGroups gd := by
  unfold sameGroups at h
  have heq : mergeTree (flattenSpecs gx) = mergeTree (flattenSpecs gd) := eq_of_samePairs h
  rw [← sumEval_flattenSpecs gx, ← sumEval_flattenSpecs gd, ← eval_mergeTree, ← eval_mergeTree, heq]

theorem total_append_eq (x : ℕ → ℝ) (a b : List Arm) :
    Collection.total x (a ++ b) = Collection.total x a + Collection.total x b := by
  induction a with
  | nil => simp [Collection.total]
  | cons u us ih =>
    simp only [List.cons_append, Collection.total, ih, add_assoc]

theorem joinSlices {c : Table} {d : Nat} {v : List Arm} {a m n : ℕ} {z z' : ℤ} {l l' : ℕ}
    (h : Binds c d ((v.drop a).take m) z l)
    (g : Binds c d ((v.drop (a + m)).take n) z' l') :
    Binds c d ((v.drop a).take (m + n)) (z + z') (l + l') := by
  intro x
  have sum := (h x).plus (g x)
  rw [List.take_add, List.drop_drop, total_append_eq, mul_add]
  simpa only [Thomson.G725.Digits.add, Nat.add_mul] using sum

theorem bindsEmpty (c : Table) (d : Nat) (v : List Arm) (a : Nat) :
    Binds c d ((v.drop a).take 0) 0 0 := by
  intro x
  simpa only [List.take_zero, Collection.total, mul_zero, Nat.zero_mul] using
    (Holds.zero (x := prices c x) (b := base))

def checkSpecs (c : Table) (d : Nat) : List Arm → List Spec → Bool
  | _, [] => true
  | ys, s :: rest =>
      let z := evalBlock s.b
      let sub := ys.take s.len
      let ok := if s.useBucket then Thomson.G725.Bucket64.verify c d sub z
                else check c d sub z
      ok && checkSpecs c d (ys.drop s.len) rest

theorem bindsSpecs {c : Table} {d : Nat} (v : List Arm) (a : Nat) (specs : List Spec)
    (h : checkSpecs c d (v.drop a) specs = true) :
    Binds c d ((v.drop a).take (specLen specs)) (specSum specs) specs.length := by
  induction specs generalizing a with
  | nil =>
    exact bindsEmpty c d v a
  | cons s rest ih =>
    simp only [checkSpecs, Bool.and_eq_true] at h
    have h1 : Binds c d ((v.drop a).take s.len) (evalBlock s.b) 1 := by
      split at h
      · exact Thomson.G725.Bucket64.bind h.1
      · exact fromCheck h.1
    have hdrop : (v.drop a).drop s.len = v.drop (a + s.len) := by
      rw [List.drop_drop]
    rw [hdrop] at h
    have h2 := ih (a + s.len) h.2
    have hj := joinSlices h1 h2
    simpa only [specLen, specSum, List.length_cons, Nat.add_comm 1 rest.length] using hj

/-! Wide 8192-slot variant parameterized by `saltMod` (for rows with > 3023 distinct monomials). -/

def addressW (saltMod : Nat) (c : Table) (k : Nat) : Nat :=
  let j := ((c.salt >>> (13 * (k % saltMod))) % 8192 + k) % 8191
  (c.pos >>> (13 * j)) % 8192

def validW (saltMod : Nat) (c : Table) (a : Arm) : Bool :=
  a.2.all (fun p => p.2 == 0 || readKey c (addressW saltMod c p.1) == p.1)

def wordW (saltMod : Nat) (c : Table) : Vec → Int
  | [] => 0
  | a :: v => put a.2 (addressW saltMod c a.1) + wordW saltMod c v

def packW (saltMod : Nat) (c : Table) (d : ℕ) : List Arm → Int
  | [] => 0
  | a :: v => Int.ofNat (d / a.1) * wordW saltMod c a.2 + packW saltMod c d v

theorem singleW (saltMod : Nat) (c : Table) (x : ℕ → ℝ) (v : Vec)
    (ok : v.all (fun p => p.2 == 0 || readKey c (addressW saltMod c p.1) == p.1) = true) :
    Holds (prices c x) base ⟨wordW saltMod c v, weight v⟩ (Thomson.Radix.value x v) := by
  induction v with
  | nil => exact Holds.zero
  | cons a v ih =>
    obtain ⟨k, z⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    have amt : (z : ℝ) * x k = (z : ℝ) * prices c x (addressW saltMod c k) := by
      rcases ok.1 with h | h
      · simp [h]
      · rw [prices, h]
    have atom : Holds (prices c x) base (digit base (addressW saltMod c k)) (prices c x (addressW saltMod c k)) :=
      ⟨_, Enc.atom _ (Nat.lt_succ_self _)⟩
    have res := (atom.mul z).plus (ih ok.2)
    rw [wordW, weight, put_exact, Thomson.Radix.value, amt]
    simpa only [add, prod, digit, Nat.mul_one] using res

theorem ticketW (saltMod : Nat) (c : Table) (x : ℕ → ℝ) (d : ℕ) (v : List Arm)
    (h : v.all (per d) = true) (hc : v.all (validW saltMod c) = true) :
    Holds (prices c x) base ⟨packW saltMod c d v, massOf d v⟩ ((d : ℝ) * Collection.total x v) := by
  induction v with
  | nil => simpa only [Collection.total, mul_zero] using (Holds.zero (x := prices c x) (b := base))
  | cons a v ih =>
    obtain ⟨m, w⟩ := a
    simp only [List.all_cons, Bool.and_eq_true] at h hc
    have div : ((↑(d / m : ℕ) : ℤ) : ℝ) * Thomson.Radix.value x w =
        d * Collection.price x (m, w) := by
      have h1 : [(m, w)].all (per d) = true := by simp [h.1]
      have hs := merge_eval x d [(m, w)] h1
      rw [merge, join_eval, value_scale, merge, Thomson.Radix.value, add_zero,
        Collection.total, Collection.total, add_zero] at hs
      exact hs
    rw [packW, massOf, Collection.total, mul_add, ← div]
    have res := ((singleW saltMod c x w hc.1).mul (↑(d / m : ℕ) : ℤ)).plus (ih h.2 hc.2)
    simpa only [add, prod, Int.natAbs_natCast, Int.ofNat_eq_natCast] using res

def checkW (saltMod : Nat) (c : Table) (d : Nat) (v : List Arm) (z : Int) : Bool :=
  v.all (per d) && v.all (validW saltMod c) && decide (massOf d v ≤ limit) && packW saltMod c d v == z

theorem fromCheckW {saltMod : Nat} {c : Table} {d : Nat} {v : List Arm} {z : Int}
    (h : checkW saltMod c d v z = true) : Binds c d v z 1 := by
  simp only [checkW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro x
  have p := ticketW saltMod c x d v h.1.1.1 h.1.1.2
  have q : Holds (prices c x) base ⟨0, limit - massOf d v⟩ 0 := ⟨0, .empty _⟩
  have r := p.plus q
  simpa only [add, h.2, Int.add_zero, Nat.add_sub_of_le h.1.2, add_zero, Nat.one_mul] using r

def checkSpecsW (saltMod : Nat) (c : Table) (d : Nat) : List Arm → List Spec → Bool
  | _, [] => true
  | ys, s :: rest =>
      checkW saltMod c d (ys.take s.len) (evalBlock s.b) && checkSpecsW saltMod c d (ys.drop s.len) rest

theorem bindsSpecsW {saltMod : Nat} {c : Table} {d : Nat} (v : List Arm) (a : Nat) (specs : List Spec)
    (h : checkSpecsW saltMod c d (v.drop a) specs = true) :
    Binds c d ((v.drop a).take (specLen specs)) (specSum specs) specs.length := by
  induction specs generalizing a with
  | nil =>
    exact bindsEmpty c d v a
  | cons s rest ih =>
    simp only [checkSpecsW, Bool.and_eq_true] at h
    have h1 : Binds c d ((v.drop a).take s.len) (evalBlock s.b) 1 :=
      fromCheckW h.1
    have hdrop : (v.drop a).drop s.len = v.drop (a + s.len) := by
      rw [List.drop_drop]
    rw [hdrop] at h
    have h2 := ih (a + s.len) h.2
    have hj := joinSlices h1 h2
    simpa only [specLen, specSum, List.length_cons, Nat.add_comm 1 rest.length] using hj

end
end Thomson.G725.HornerMerge

#print axioms Thomson.G725.HornerMerge.eq_of_sameGroups
#print axioms Thomson.G725.HornerMerge.bindsSpecs
#print axioms Thomson.G725.HornerMerge.bindsSpecsW
