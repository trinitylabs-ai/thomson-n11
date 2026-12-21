import Svec
set_option Elab.async false
namespace FromData

/- An inexpensive proposal only. A zero denominator, inaccurate root or
   unusable pivot can never imply positivity without the integer row test. -/
def approx (u : Nat) : Nat :=
  (List.range 8).foldl (fun a _ => (a + u / a) / 2) (2 ^ ((u.log2+2)/2))
def next (A : Nat → Nat → ℤ) (d : ℤ) (prev : List (List ℤ)) (i : Nat)
    (row : List ℤ) (j : Nat) : List ℤ :=
  let v := if i = j then row else prev[j]?.getD []
  let b := (row.zipWith (· * ·) v).sum
  let q := if i = j then Int.ofNat (approx ((A i j * Svec.K + d) - b).toNat)
           else
             let denom := (v[j]?).getD 0
             (A i j * Svec.R - b + denom / 2) / denom
  row ++ [q]
def hint (n : Nat) (A : Nat → Nat → ℤ) (d : ℤ) : List (List ℤ) :=
  (List.range n).foldl
    (fun prev i => prev ++ [(List.range (i+1)).foldl (next A d prev i) []]) []
def useHint {n : Nat} (h : List (List ℤ)) (i j : Fin n) : ℤ :=
  ((h[i.val]?.getD [])[j.val]?).getD 0
def tri (i j : Nat) : Nat := (max i j * (max i j + 1))/2 + min i j
def unpack (b w i : Nat) : ℤ :=
  Int.ofNat ((b >>> (w*i)) % (2^w)) - Int.ofNat (2^(w-1))
end FromData
