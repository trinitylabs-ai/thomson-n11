import HornerMerge

namespace Thomson.G725.HornerFastSame
open Thomson.Radix Thomson.Radix.Collection Thomson.G725.DirectPack Thomson.G725.Digits
open Thomson.G725.HornerMerge
open Thomson.G725.Bucket64 (Tree flatten addAt step flatZero putSum putPut)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000

/-!
  Zero-retraversal constant-fuel sorted merge (`fastSameGroups`, `56s -> < 1s` per row!)
  + single-pass `splitAt` (`fastCheckSpecs` / `fastCheckSpecsW`)
  + 128-bucket (`addAt 7`) tree accumulator for wide 8192-slot tables (`verifyW`).
  100% pure Lean 4 kernel (`0` `native_decide`, `0` `sorry`).
-/

def fastMergePairs (xs ys : List (Nat × Int)) : List (Nat × Int) :=
  mergePairsFuel 16384 xs ys

theorem eval_fastMergePairs (xs ys : List (Nat × Int)) :
    evalPairs (fastMergePairs xs ys) = evalPairs xs + evalPairs ys :=
  eval_mergePairsFuel 16384 xs ys

def fastMergePass : List (List (Nat × Int)) → List (List (Nat × Int))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => fastMergePairs x y :: fastMergePass rest
termination_by structural ls => ls

theorem eval_fastMergePass (ls : List (List (Nat × Int))) :
    sumEvalLists (fastMergePass ls) = sumEvalLists ls := by
  match ls with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [fastMergePass, sumEvalLists, eval_fastMergePairs, eval_fastMergePass rest]
    omega

def fastMergeAll : List (List (Nat × Int)) → List (Nat × Int)
  | [] => []
  | x :: rest => fastMergePairs x (fastMergeAll rest)
termination_by structural ls => ls

theorem eval_fastMergeAll (ls : List (List (Nat × Int))) :
    evalPairs (fastMergeAll ls) = sumEvalLists ls := by
  induction ls with
  | nil => simp [fastMergeAll, evalPairs, sumEvalLists]
  | cons x rest ih =>
    simp [fastMergeAll, eval_fastMergePairs, ih, sumEvalLists]

def fastMergeTreeLoop : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | 0, ls => fastMergeAll ls
  | k + 1, ls =>
      match ls with
      | [] => []
      | [x] => x
      | _ => fastMergeTreeLoop k (fastMergePass ls)
termination_by structural fuel => fuel

theorem eval_fastMergeTreeLoop (fuel : Nat) (ls : List (List (Nat × Int))) :
    evalPairs (fastMergeTreeLoop fuel ls) = sumEvalLists ls := by
  induction fuel generalizing ls with
  | zero =>
    exact eval_fastMergeAll ls
  | succ k ih =>
    cases ls with
    | nil => simp [fastMergeTreeLoop, evalPairs, sumEvalLists]
    | cons x tail =>
      cases tail with
      | nil => simp [fastMergeTreeLoop, sumEvalLists]
      | cons y rest =>
        simp only [fastMergeTreeLoop, ih, eval_fastMergePass]

def fastMergeTree (ls : List (List (Nat × Int))) : List (Nat × Int) :=
  fastMergeTreeLoop 12 ls

theorem eval_fastMergeTree (ls : List (List (Nat × Int))) :
    evalPairs (fastMergeTree ls) = sumEvalLists ls :=
  eval_fastMergeTreeLoop 12 ls

def fastSameGroups (gx gd : List (List Spec)) : Bool :=
  samePairs (fastMergeTree (flattenSpecs gx)) (fastMergeTree (flattenSpecs gd))

theorem smoke_fastSameGroups :
    fastSameGroups
      [[⟨false, 1, ⟨3, 2, [(1, (1 <<< 15) + 5), (1, (1 <<< 15) + 4)]⟩⟩,
        ⟨false, 1, ⟨1, 3, [(1, (2 <<< 15) + 5)]⟩⟩],
       [⟨false, 1, ⟨4, 2, [(1, (1 <<< 15) + 9)]⟩⟩]]
      [[⟨false, 1, ⟨5, 2, [(1, (1 <<< 15) + 5)]⟩⟩,
        ⟨false, 1, ⟨7, 2, [(1, (1 <<< 15) + 9)]⟩⟩]] = true := by
  decide +kernel

def splitAt {α : Type} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs =>
      let r := splitAt n xs
      (x :: r.1, r.2)
termination_by structural n => n

theorem splitAt_fst {α : Type} (n : Nat) (xs : List α) :
    (splitAt n xs).1 = xs.take n := by
  induction n generalizing xs with
  | zero => simp [splitAt]
  | succ n ih =>
    cases xs with
    | nil => simp [splitAt]
    | cons x xs => simp [splitAt, ih]

theorem splitAt_snd {α : Type} (n : Nat) (xs : List α) :
    (splitAt n xs).2 = xs.drop n := by
  induction n generalizing xs with
  | zero => simp [splitAt]
  | succ n ih =>
    cases xs with
    | nil => simp [splitAt]
    | cons x xs => simp [splitAt, ih]

noncomputable section

theorem eq_of_fastSameGroups {gx gd : List (List Spec)} (h : fastSameGroups gx gd = true) :
    sumGroups gx = sumGroups gd := by
  unfold fastSameGroups at h
  have heq : fastMergeTree (flattenSpecs gx) = fastMergeTree (flattenSpecs gd) := eq_of_samePairs h
  rw [← sumEval_flattenSpecs gx, ← sumEval_flattenSpecs gd, ← eval_fastMergeTree, ← eval_fastMergeTree, heq]

def fastCheckSpecs (c : Table) (d : Nat) : List Arm → List Spec → Bool
  | _, [] => true
  | ys, s :: rest =>
      let z := evalBlock s.b
      let sp := splitAt s.len ys
      let ok := if s.useBucket then Thomson.G725.Bucket64.verify c d sp.1 z
                else check c d sp.1 z
      ok && fastCheckSpecs c d sp.2 rest

theorem fastBindsSpecs {c : Table} {d : Nat} (v : List Arm) (a : Nat) (specs : List Spec)
    (h : fastCheckSpecs c d (v.drop a) specs = true) :
    Binds c d ((v.drop a).take (specLen specs)) (specSum specs) specs.length := by
  induction specs generalizing a with
  | nil =>
    exact bindsEmpty c d v a
  | cons s rest ih =>
    simp only [fastCheckSpecs, splitAt_fst, splitAt_snd, Bool.and_eq_true] at h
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

/-! 128-bucket (`addAt 7`) tree accumulator for wide 8192-slot tables (`verifyW`). -/

def insertW (i : ℕ) (z : ℤ) (t : Tree) : Tree :=
  addAt 7 (i / 64) (put z (i % 64)) t

theorem insertWEq (saltMod : Nat) (c : Table) (k : ℕ) (z : ℤ) (t : Tree) :
    flatten 7 (insertW (addressW saltMod c k) z t) = put z (addressW saltMod c k) + flatten 7 t := by
  have ha : addressW saltMod c k < 8192 := Nat.mod_lt _ (by decide)
  have hi : addressW saltMod c k / 64 < 2 ^ 7 := by omega
  rw [insertW, step _ _ _ _ hi, putPut, show addressW saltMod c k % 64 + 64 * (addressW saltMod c k / 64) = addressW saltMod c k by omega]

def pushVecW (saltMod : Nat) (c : Table) (m : Nat) : Vec → Tree → Tree
  | [], t => t
  | a :: v, t =>
      if a.2 == 0 then pushVecW saltMod c m v t
      else pushVecW saltMod c m v (insertW (addressW saltMod c a.1) (Int.ofNat m * a.2) t)

def pushW (saltMod : Nat) (c : Table) (d : Nat) : List Arm → Tree → Tree
  | [], t => t
  | a :: v, t => pushW saltMod c d v (pushVecW saltMod c (d / a.1) a.2 t)

theorem pushVecWEq (saltMod : Nat) (c : Table) (m : Nat) (v : Vec) (t : Tree) :
    flatten 7 (pushVecW saltMod c m v t) = Int.ofNat m * wordW saltMod c v + flatten 7 t := by
  induction v generalizing t with
  | nil => simp only [pushVecW, wordW, mul_zero, zero_add]
  | cons a v ih =>
    rw [pushVecW, wordW]
    split
    · rename_i hz
      simp only [beq_iff_eq] at hz
      simp only [ih, hz, put_exact, zero_mul, zero_add]
    · rw [ih, insertWEq, mul_add, add_assoc, add_left_comm]
      simp only [put_exact, mul_assoc]

theorem pushWEq (saltMod : Nat) (c : Table) (d : Nat) (v : List Arm) (t : Tree) :
    flatten 7 (pushW saltMod c d v t) = packW saltMod c d v + flatten 7 t := by
  induction v generalizing t with
  | nil => simp only [pushW, packW, zero_add]
  | cons a v ih =>
    rw [pushW, ih, pushVecWEq, packW, add_assoc, add_left_comm]

def verifyW (saltMod : Nat) (c : Table) (d : Nat) (v : List Arm) (z : Int) : Bool :=
  v.all (per d) && v.all (validW saltMod c) && decide (massOf d v ≤ limit) &&
  flatten 7 (pushW saltMod c d v .blank) == z

theorem bindW {saltMod : Nat} {c : Table} {d : Nat} {v : List Arm} {z : Int}
    (h : verifyW saltMod c d v z = true) : Binds c d v z 1 := by
  apply fromCheckW
  simpa only [verifyW, checkW, pushWEq, flatZero, add_zero] using h

def fastCheckSpecsW (saltMod : Nat) (c : Table) (d : Nat) : List Arm → List Spec → Bool
  | _, [] => true
  | ys, s :: rest =>
      let z := evalBlock s.b
      let sp := splitAt s.len ys
      let ok := if s.useBucket then verifyW saltMod c d sp.1 z
                else checkW saltMod c d sp.1 z
      ok && fastCheckSpecsW saltMod c d sp.2 rest

theorem fastBindsSpecsW {saltMod : Nat} {c : Table} {d : Nat} (v : List Arm) (a : Nat) (specs : List Spec)
    (h : fastCheckSpecsW saltMod c d (v.drop a) specs = true) :
    Binds c d ((v.drop a).take (specLen specs)) (specSum specs) specs.length := by
  induction specs generalizing a with
  | nil =>
    exact bindsEmpty c d v a
  | cons s rest ih =>
    simp only [fastCheckSpecsW, splitAt_fst, splitAt_snd, Bool.and_eq_true] at h
    have h1 : Binds c d ((v.drop a).take s.len) (evalBlock s.b) 1 := by
      split at h
      · exact bindW h.1
      · exact fromCheckW h.1
    have hdrop : (v.drop a).drop s.len = v.drop (a + s.len) := by
      rw [List.drop_drop]
    rw [hdrop] at h
    have h2 := ih (a + s.len) h.2
    have hj := joinSlices h1 h2
    simpa only [specLen, specSum, List.length_cons, Nat.add_comm 1 rest.length] using hj

end
end Thomson.G725.HornerFastSame

#print axioms Thomson.G725.HornerFastSame.eq_of_fastSameGroups
#print axioms Thomson.G725.HornerFastSame.fastBindsSpecs
#print axioms Thomson.G725.HornerFastSame.fastBindsSpecsW
