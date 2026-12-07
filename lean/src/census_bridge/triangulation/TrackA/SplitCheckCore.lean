import Mathlib.Data.Nat.Bitwise

/-!
# Fast kernel-reducible bitmask checker for vertex-split catalog coverage

All operations use pure `Nat` arithmetic, bitmasks, and short `List`s so that
`decide +kernel` evaluates thousands of split-coverage certificates per second
with zero extra axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace Thomson.DelaunayHandoff.SphereTriang.SplitCheck

/-- Sort three `Nat`s in ascending order `a ≤ b ≤ c`. -/
@[inline] def sort3 (x y z : Nat) : Nat × Nat × Nat :=
  let (x, y) := if x ≤ y then (x, y) else (y, x)
  let (y, z) := if y ≤ z then (y, z) else (z, y)
  let (x, y) := if x ≤ y then (x, y) else (y, x)
  (x, y, z)

/-- Bijective triangle index in `0..164` for `0 ≤ a < b < c < 11`:
`C(c, 3) + C(b, 2) + a`. -/
@[inline] def triIdx (a b c : Nat) : Nat :=
  c * (c - 1) * (c - 2) / 6 + b * (b - 1) / 2 + a

/-- Bitmask bit for an unsorted triple `(x, y, z)`. -/
@[inline] def triBit (x y z : Nat) : Nat :=
  let (a, b, c) := sort3 x y z
  1 <<< triIdx a b c

/-- Bijective pair index in `0..54` for `0 ≤ a < b < 11`: `C(b, 2) + a`. -/
@[inline] def pairIdx (a b : Nat) : Nat :=
  if a ≤ b then b * (b - 1) / 2 + a else a * (a - 1) / 2 + b

@[inline] def pairBit (a b : Nat) : Nat :=
  1 <<< pairIdx a b

/-- Decode `numFaces` faces from a base-1331 packed `Nat` word (base-11 digits per face). -/
def decodeFaces : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | k + 1, w =>
    let a := w % 11
    let b := (w / 11) % 11
    let c := (w / 121) % 11
    (a, b, c) :: decodeFaces k (w / 1331)

/-- Convert a list of faces to its 165-bit `Nat` bitmask. -/
def facesMask (fs : List (Nat × Nat × Nat)) : Nat :=
  fs.foldl (fun acc (a, b, c) => acc ||| triBit a b c) 0

/-- Extract the two link neighbors of `u` around `v` from `fs` (returns pair of neighbors). -/
def linkNeighbors (fs : List (Nat × Nat × Nat)) (v u : Nat) : List Nat :=
  fs.foldl (fun acc (a, b, c) =>
    if a == v then
      if b == u then c :: acc else if c == u then b :: acc else acc
    else if b == v then
      if a == u then c :: acc else if c == u then a :: acc else acc
    else if c == v then
      if a == u then b :: acc else if b == u then a :: acc else acc
    else acc) []

/-- All vertices in the link of `v` (sorted ascending, duplicate-free, for `v < n`). -/
def linkVertsList (n : Nat) (fs : List (Nat × Nat × Nat)) (v : Nat) : List Nat :=
  (List.range n).filter (fun u =>
    u != v && fs.any (fun (a, b, c) =>
      (a == v || b == v || c == v) && (a == u || b == u || c == u)))

/-- Minimum element of a nonempty `List Nat`. -/
def listMin : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (fun m y => if y < m then y else m) x

/-- Walk the link cycle of `v` starting at `start`, stepping to `curr`, with `fuel` steps. -/
def walkCycle (fs : List (Nat × Nat × Nat)) (v start prev curr : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if curr == start then []
    else
      let nbrs := linkNeighbors fs v curr
      let nxt := match nbrs.filter (fun w => w != prev) with
        | [w] => w
        | _ => start
      curr :: walkCycle fs v start curr nxt fuel

/-- Canonical link cycle of `v` (matching `hull_catalog_verify.py`: smallest start,
smaller of its two link neighbors next). -/
def linkCycle (n : Nat) (fs : List (Nat × Nat × Nat)) (v : Nat) : List Nat :=
  let verts := linkVertsList n fs v
  match verts with
  | [] => []
  | first :: _ =>
    let nbrs := linkNeighbors fs v first
    let second := listMin nbrs
    first :: walkCycle fs v first first second verts.length

/-- Rotate a cycle list so that `a` is at the head. -/
def rotateTo (a : Nat) (cyc : List Nat) : List Nat :=
  let rec go (acc : List Nat) : List Nat → List Nat
    | [] => cyc
    | x :: xs => if x == a then x :: (xs ++ acc.reverse) else go (x :: acc) xs
  go [] cyc

/-- Compute the bitmask of link edges on the forward arc from `a` to `b` in `cyc`,
and the bitmask of all link edges in `cyc`. -/
def arcEdgeMasks (cyc : List Nat) (a b : Nat) : Nat × Nat :=
  let rot := rotateTo a cyc
  let rec go (inArc : Bool) (fwd allE : Nat) : List Nat → Nat × Nat
    | [] => (fwd, allE)
    | [x] =>
      let bit := pairBit x a
      (if inArc then fwd ||| bit else fwd, allE ||| bit)
    | x :: y :: rest =>
      let bit := pairBit x y
      let fwd' := if inArc then fwd ||| bit else fwd
      let inArc' := if inArc && y == b then false else inArc
      go inArc' fwd' (allE ||| bit) (y :: rest)
  go true 0 0 rot

/-- Apply permutation `perm` (packed as base-11 digits in a `Nat`) to vertex `x`. -/
@[inline] def permAt (permWord x : Nat) : Nat :=
  (permWord / (11 ^ x)) % 11

/-- Check that `permWord` encodes a bijection on `0..n-1` via a single `n`-bit mask. -/
def checkPerm (n permWord : Nat) : Bool :=
  let rec go (k : Nat) (w : Nat) (mask : Nat) : Bool :=
    match k with
    | 0 => mask == (1 <<< n) - 1
    | k' + 1 =>
      let d := w % 11
      if d < n then go k' (w / 11) (mask ||| (1 <<< d)) else false
  go n permWord 0

/-- Compute the image bitmask of splitting `fs` (on `nPrev` vertices) at `(v, a, b, side)`
and relabeling by `permWord` (on `nPrev + 1` vertices). -/
def splitImageMask (nPrev : Nat) (fs : List (Nat × Nat × Nat))
    (v a b side : Nat) (cyc : List Nat) (permWord : Nat) : Nat :=
  let (fwd, allE) := arcEdgeMasks cyc a b
  let moved := if side == 0 then fwd else allE ^^^ fwd
  let p (x : Nat) : Nat := permAt permWord x
  let pV := p v
  let pNew := p nPrev
  let base := fs.foldl (fun acc (x, y, z) =>
    if x == v then
      let m := (moved &&& pairBit y z) != 0
      acc ||| triBit (if m then pNew else pV) (p y) (p z)
    else if y == v then
      let m := (moved &&& pairBit x z) != 0
      acc ||| triBit (p x) (if m then pNew else pV) (p z)
    else if z == v then
      let m := (moved &&& pairBit x y) != 0
      acc ||| triBit (p x) (p y) (if m then pNew else pV)
    else
      acc ||| triBit (p x) (p y) (p z)) 0
  base ||| triBit pV pNew (p a) ||| triBit pV pNew (p b)

/-- Verify a single split row `(v, a, b, side, childIdx, permWord)` against `childMask`. -/
def checkOneRow (nPrev : Nat) (fs : List (Nat × Nat × Nat)) (cyc : List Nat)
    (v a b side : Nat) (childMask permWord : Nat) : Bool :=
  checkPerm (nPrev + 1) permWord &&
  splitImageMask nPrev fs v a b side cyc permWord == childMask

/-- Generate all ordered pairs `(a, b)` with `a < b` from a sorted list `xs`. -/
def orderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

/-- Verify all `(a, b, side)` split rows for one `(parent, v)` against a list of
`(childIdx, permWord)` pairs in canonical order, also checking `childIdx < childCount`. -/
def checkVertexRows (nPrev childCount : Nat) (fs : List (Nat × Nat × Nat)) (v : Nat)
    (childMaskOf : Nat → Nat) (rows : List (Nat × Nat)) : Bool :=
  let cyc := linkCycle nPrev fs v
  let verts := linkVertsList nPrev fs v
  let pairs := orderedPairs verts
  let rec go : List (Nat × Nat) → List (Nat × Nat) → Bool
    | [], [] => true
    | (a, b) :: ps, (c0, p0) :: (c1, p1) :: rs =>
      (c0 < childCount) &&
      (c1 < childCount) &&
      checkOneRow nPrev fs cyc v a b 0 (childMaskOf c0) p0 &&
      checkOneRow nPrev fs cyc v a b 1 (childMaskOf c1) p1 &&
      go ps rs
    | _, _ => false
  go pairs rows

/-- Check that `decodeFaces numFaces (wordOf i)` has bitmask `maskOf i` for `i ∈ [lo, hi)`. -/
def checkMasksRange (numFaces : Nat) (wordOf maskOf : Nat → Nat) (lo count : Nat) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    (facesMask (decodeFaces numFaces (wordOf lo)) == maskOf lo) &&
    checkMasksRange numFaces wordOf maskOf (lo + 1) k

theorem checkVertexRows_go_sound (nPrev childCount : Nat) (fs : List (Nat × Nat × Nat))
    (cyc : List Nat) (v : Nat) (childMaskOf : Nat → Nat) :
    ∀ (ps : List (Nat × Nat)) (rs : List (Nat × Nat)),
      checkVertexRows.go nPrev childCount fs v childMaskOf cyc ps rs = true →
      ∀ a b side, (a, b) ∈ ps → side < 2 →
        ∃ cid < childCount, ∃ permWord : Nat,
          checkOneRow nPrev fs cyc v a b side (childMaskOf cid) permWord = true
  | [], [], _, _, _, _, hmem, _ => by cases hmem
  | [], _ :: _, h, _, _, _, _, _ => by simp [checkVertexRows.go] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [checkVertexRows.go] at h
  | _ :: _, [_], h, _, _, _, _, _ => by simp [checkVertexRows.go] at h
  | (a', b') :: ps, (c0, p0) :: (c1, p1) :: rs, h, a, b, side, hmem, hside => by
    simp only [checkVertexRows.go, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hc0, hc1⟩, h0⟩, h1⟩, hrest⟩ := h
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with ha hb
      subst ha; subst hb
      match side with
      | 0 => exact ⟨c0, hc0, p0, h0⟩
      | 1 => exact ⟨c1, hc1, p1, h1⟩
      | s + 2 => omega
    · exact checkVertexRows_go_sound nPrev childCount fs cyc v childMaskOf ps rs hrest a b side htail hside

theorem checkVertexRows_sound {nPrev childCount : Nat} {fs : List (Nat × Nat × Nat)} {v : Nat}
    {childMaskOf : Nat → Nat} {rows : List (Nat × Nat)}
    (h : checkVertexRows nPrev childCount fs v childMaskOf rows = true)
    {a b side : Nat}
    (hab : (a, b) ∈ orderedPairs (linkVertsList nPrev fs v))
    (hside : side < 2) :
    ∃ cid < childCount, ∃ permWord : Nat,
      checkOneRow nPrev fs (linkCycle nPrev fs v) v a b side (childMaskOf cid) permWord = true :=
  checkVertexRows_go_sound nPrev childCount fs (linkCycle nPrev fs v) v childMaskOf
    (orderedPairs (linkVertsList nPrev fs v)) rows h a b side hab hside

theorem checkMasksRange_sound (numFaces : Nat) (wordOf maskOf : Nat → Nat) :
    ∀ (lo count : Nat),
      checkMasksRange numFaces wordOf maskOf lo count = true →
      ∀ i, lo ≤ i → i < lo + count →
        facesMask (decodeFaces numFaces (wordOf i)) = maskOf i
  | _, 0, _, _, h1, h2 => by omega
  | lo, k + 1, h, i, h1, h2 => by
    simp only [checkMasksRange, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : i = lo
    · subst heq; exact h.1
    · exact checkMasksRange_sound numFaces wordOf maskOf (lo + 1) k h.2 i (by omega) (by omega)

/-- Check all vertices `v < nPrev` for all parent IDs in `[loPid, loPid + countPid)`. -/
def checkRangePV (nPrev childCount : Nat)
    (parentWordOf childMaskOf : Nat → Nat)
    (rowsOf : Nat → Nat → List (Nat × Nat))
    (loPid countPid : Nat) : Bool :=
  match countPid with
  | 0 => true
  | k + 1 =>
    let fs := decodeFaces (2 * nPrev - 4) (parentWordOf loPid)
    let okV := (List.range nPrev).all (fun v =>
      checkVertexRows nPrev childCount fs v childMaskOf (rowsOf loPid v))
    okV && checkRangePV nPrev childCount parentWordOf childMaskOf rowsOf (loPid + 1) k

theorem checkRangePV_sound (nPrev childCount : Nat)
    (parentWordOf childMaskOf : Nat → Nat)
    (rowsOf : Nat → Nat → List (Nat × Nat)) :
    ∀ (loPid countPid : Nat),
      checkRangePV nPrev childCount parentWordOf childMaskOf rowsOf loPid countPid = true →
      ∀ pid, loPid ≤ pid → pid < loPid + countPid →
      ∀ v, v < nPrev →
      ∀ a b side,
        (a, b) ∈ orderedPairs (linkVertsList nPrev (decodeFaces (2 * nPrev - 4) (parentWordOf pid)) v) →
        side < 2 →
        ∃ cid < childCount, ∃ permWord : Nat,
          checkOneRow nPrev (decodeFaces (2 * nPrev - 4) (parentWordOf pid))
            (linkCycle nPrev (decodeFaces (2 * nPrev - 4) (parentWordOf pid)) v)
            v a b side (childMaskOf cid) permWord = true
  | _, 0, _, _, h1, h2, _, _, _, _, _, _, _ => by omega
  | loPid, k + 1, h, pid, h1, h2, v, hv, a, b, side, hab, hside => by
    simp only [checkRangePV, Bool.and_eq_true] at h
    by_cases heq : pid = loPid
    · subst heq
      have hvok := List.all_eq_true.mp h.1 v (List.mem_range.mpr hv)
      exact checkVertexRows_sound hvok hab hside
    · exact checkRangePV_sound nPrev childCount parentWordOf childMaskOf rowsOf
        (loPid + 1) k h.2 pid (by omega) (by omega) v hv a b side hab hside

end Thomson.DelaunayHandoff.SphereTriang.SplitCheck
