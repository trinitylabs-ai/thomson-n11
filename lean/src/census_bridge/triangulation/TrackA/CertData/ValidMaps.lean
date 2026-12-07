import census_bridge.triangulation.TrackA.CertData.CatalogMaps

/-!
# Kernel-verified well-formedness of all 1,555 catalog maps and 306 parent link cycles

Proves by `decide +kernel` (in ~2 seconds):
1. Every catalog map `id < mapCount n` (`4 ≤ n ≤ 11`) decodes to a duplicate-free list of
   strictly increasing triples `0 ≤ x < y < z < n`.
2. For every parent map `pid < mapCount m` (`4 ≤ m ≤ 10`) and vertex `v < m`,
   `linkCycle m fs v` is a genuine simple cycle (`Nodup`, length ≥ 3) whose consecutive edges
   match the link edges of `v` in `fs`, and `linkVertsList m fs v` is strictly increasing.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.CertData

open SplitCheck

/-- Check that every triple in `fs` is strictly increasing and `< n`, and `fs` is duplicate-free. -/
def checkFacesValid (n : Nat) (fs : List (Nat × Nat × Nat)) : Bool :=
  fs.all (fun (a, b, c) => a < b && b < c && c < n) &&
  fs.Nodup

/-- Bitmask of all link edges of `v` directly from `fs`. -/
def fsLinkEdgesMask (fs : List (Nat × Nat × Nat)) (v : Nat) : Nat :=
  fs.foldl (fun acc (a, b, c) =>
    if a == v then acc ||| pairBit b c
    else if b == v then acc ||| pairBit a c
    else if c == v then acc ||| pairBit a b
    else acc) 0

/-- Bitmask of consecutive cyclic edges of a nonempty list `cyc`. -/
def cycleEdgesMask : List Nat → Nat
  | [] => 0
  | first :: rest =>
    let rec go (prev : Nat) (acc : Nat) : List Nat → Nat
      | [] => acc ||| pairBit prev first
      | x :: xs => go x (acc ||| pairBit prev x) xs
    go first 0 rest

/-- Check that `xs` is strictly increasing. -/
def isStrictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x < y) && isStrictSorted (y :: rest)

/-- Check that `linkCycle m fs v` is a valid simple cycle matching `fs`'s link edges at `v`. -/
def checkParentLink (m : Nat) (fs : List (Nat × Nat × Nat)) (v : Nat) : Bool :=
  let cyc := linkCycle m fs v
  let verts := linkVertsList m fs v
  (3 ≤ cyc.length) &&
  cyc.Nodup &&
  (cyc.length == verts.length) &&
  isStrictSorted verts &&
  cyc.all (fun u => u < m && u != v && verts.contains u) &&
  (cycleEdgesMask cyc == fsLinkEdgesMask fs v)

def checkValidRange (n : Nat) (wordOf : Nat → Nat) (lo count : Nat) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    let fs := decodeFaces (2 * n - 4) (wordOf lo)
    checkFacesValid n fs && checkValidRange n wordOf (lo + 1) k

def checkParentLinksRange (m : Nat) (wordOf : Nat → Nat) (lo count : Nat) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    let fs := decodeFaces (2 * m - 4) (wordOf lo)
    (List.range m).all (fun v => checkParentLink m fs v) &&
    checkParentLinksRange m wordOf (lo + 1) k

theorem checkValidRange_sound (n : Nat) (wordOf : Nat → Nat) :
    ∀ lo count, checkValidRange n wordOf lo count = true →
    ∀ i, lo ≤ i → i < lo + count →
      checkFacesValid n (decodeFaces (2 * n - 4) (wordOf i)) = true
  | _, 0, _, _, h1, h2 => by omega
  | lo, k + 1, h, i, h1, h2 => by
    simp only [checkValidRange, Bool.and_eq_true] at h
    by_cases heq : i = lo
    · subst heq; exact h.1
    · exact checkValidRange_sound n wordOf (lo + 1) k h.2 i (by omega) (by omega)

theorem checkParentLinksRange_sound (m : Nat) (wordOf : Nat → Nat) :
    ∀ lo count, checkParentLinksRange m wordOf lo count = true →
    ∀ i, lo ≤ i → i < lo + count →
    ∀ v, v < m →
      checkParentLink m (decodeFaces (2 * m - 4) (wordOf i)) v = true
  | _, 0, _, _, h1, h2, _, _ => by omega
  | lo, k + 1, h, i, h1, h2, v, hv => by
    simp only [checkParentLinksRange, Bool.and_eq_true] at h
    by_cases heq : i = lo
    · subst heq; exact List.all_eq_true.mp h.1 v (List.mem_range.mpr hv)
    · exact checkParentLinksRange_sound m wordOf (lo + 1) k h.2 i (by omega) (by omega) v hv

private theorem hval4 : checkValidRange 4 wordL4 0 1 = true := by decide +kernel
private theorem hval5 : checkValidRange 5 wordL5 0 1 = true := by decide +kernel
private theorem hval6 : checkValidRange 6 wordL6 0 2 = true := by decide +kernel
private theorem hval7 : checkValidRange 7 wordL7 0 5 = true := by decide +kernel
private theorem hval8 : checkValidRange 8 wordL8 0 14 = true := by decide +kernel
private theorem hval9 : checkValidRange 9 wordL9 0 50 = true := by decide +kernel
private theorem hval10_0 : checkValidRange 10 wordL10 0 120 = true := by decide +kernel
private theorem hval10_1 : checkValidRange 10 wordL10 120 113 = true := by decide +kernel
private theorem hval11_0 : checkValidRange 11 wordL11 0 250 = true := by decide +kernel
private theorem hval11_1 : checkValidRange 11 wordL11 250 250 = true := by decide +kernel
private theorem hval11_2 : checkValidRange 11 wordL11 500 250 = true := by decide +kernel
private theorem hval11_3 : checkValidRange 11 wordL11 750 250 = true := by decide +kernel
private theorem hval11_4 : checkValidRange 11 wordL11 1000 249 = true := by decide +kernel

theorem all_maps_valid (n : Nat) (hn4 : 4 ≤ n) (hn11 : n ≤ 11)
    (id : Nat) (hid : id < mapCount n) :
    checkFacesValid n (decodeFaces (2 * n - 4) (mapWord n id)) = true := by
  have hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkValidRange_sound 4 wordL4 0 1 hval4 id (Nat.zero_le _) hid
  · exact checkValidRange_sound 5 wordL5 0 1 hval5 id (Nat.zero_le _) hid
  · exact checkValidRange_sound 6 wordL6 0 2 hval6 id (Nat.zero_le _) hid
  · exact checkValidRange_sound 7 wordL7 0 5 hval7 id (Nat.zero_le _) hid
  · exact checkValidRange_sound 8 wordL8 0 14 hval8 id (Nat.zero_le _) hid
  · exact checkValidRange_sound 9 wordL9 0 50 hval9 id (Nat.zero_le _) hid
  · if h0 : id < 120 then exact checkValidRange_sound 10 wordL10 0 120 hval10_0 id (by omega) h0
    else exact checkValidRange_sound 10 wordL10 120 113 hval10_1 id (by omega) hid
  · if h0 : id < 250 then exact checkValidRange_sound 11 wordL11 0 250 hval11_0 id (by omega) h0
    else if h1 : id < 500 then exact checkValidRange_sound 11 wordL11 250 250 hval11_1 id (by omega) h1
    else if h2 : id < 750 then exact checkValidRange_sound 11 wordL11 500 250 hval11_2 id (by omega) h2
    else if h3 : id < 1000 then exact checkValidRange_sound 11 wordL11 750 250 hval11_3 id (by omega) h3
    else exact checkValidRange_sound 11 wordL11 1000 249 hval11_4 id (by omega) hid

private theorem hlnk4 : checkParentLinksRange 4 wordL4 0 1 = true := by decide +kernel
private theorem hlnk5 : checkParentLinksRange 5 wordL5 0 1 = true := by decide +kernel
private theorem hlnk6 : checkParentLinksRange 6 wordL6 0 2 = true := by decide +kernel
private theorem hlnk7 : checkParentLinksRange 7 wordL7 0 5 = true := by decide +kernel
private theorem hlnk8 : checkParentLinksRange 8 wordL8 0 14 = true := by decide +kernel
private theorem hlnk9 : checkParentLinksRange 9 wordL9 0 50 = true := by decide +kernel
private theorem hlnk10_0 : checkParentLinksRange 10 wordL10 0 80 = true := by decide +kernel
private theorem hlnk10_1 : checkParentLinksRange 10 wordL10 80 80 = true := by decide +kernel
private theorem hlnk10_2 : checkParentLinksRange 10 wordL10 160 73 = true := by decide +kernel

theorem all_parent_links_valid (m : Nat) (hm4 : 4 ≤ m) (hm10 : m ≤ 10)
    (pid : Nat) (hpid : pid < mapCount m) (v : Nat) (hv : v < m) :
    checkParentLink m (decodeFaces (2 * m - 4) (mapWord m pid)) v = true := by
  have hm : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkParentLinksRange_sound 4 wordL4 0 1 hlnk4 pid (Nat.zero_le _) hpid v hv
  · exact checkParentLinksRange_sound 5 wordL5 0 1 hlnk5 pid (Nat.zero_le _) hpid v hv
  · exact checkParentLinksRange_sound 6 wordL6 0 2 hlnk6 pid (Nat.zero_le _) hpid v hv
  · exact checkParentLinksRange_sound 7 wordL7 0 5 hlnk7 pid (Nat.zero_le _) hpid v hv
  · exact checkParentLinksRange_sound 8 wordL8 0 14 hlnk8 pid (Nat.zero_le _) hpid v hv
  · exact checkParentLinksRange_sound 9 wordL9 0 50 hlnk9 pid (Nat.zero_le _) hpid v hv
  · if h0 : pid < 80 then exact checkParentLinksRange_sound 10 wordL10 0 80 hlnk10_0 pid (by omega) h0 v hv
    else if h1 : pid < 160 then exact checkParentLinksRange_sound 10 wordL10 80 80 hlnk10_1 pid (by omega) h1 v hv
    else exact checkParentLinksRange_sound 10 wordL10 160 73 hlnk10_2 pid (by omega) hpid v hv

end Thomson.DelaunayHandoff.SphereTriang.CertData

#print axioms Thomson.DelaunayHandoff.SphereTriang.CertData.all_maps_valid
#print axioms Thomson.DelaunayHandoff.SphereTriang.CertData.all_parent_links_valid
