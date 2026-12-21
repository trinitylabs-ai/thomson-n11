import Init
set_option Elab.async false
namespace N725Fast
def K : Int := 18446744073709551616
def R : Int := 13043817825332782212
def ab (x : Int) : Int := Int.ofNat x.natAbs
def approx (u : Nat) : Nat :=
  (List.range 8).foldl (fun a _ => (a + u / a) / 2) (2 ^ ((u.log2+2)/2))
def next (A : Nat → Nat → Int) (d : Int) (prev : List (List Int)) (i : Nat)
    (row : List Int) (j : Nat) : List Int :=
  let v := if i = j then row else prev[j]?.getD []
  let b := (row.zipWith (· * ·) v).sum
  let q := if i = j then Int.ofNat (approx ((A i j * K + d) - b).toNat)
           else
             let denom := (v[j]?).getD 0
             (A i j * R - b + denom / 2) / denom
  row ++ [q]
def hint (n : Nat) (A : Nat → Nat → Int) (d : Int) : List (List Int) :=
  (List.range n).foldl
    (fun prev i => prev ++ [(List.range (i+1)).foldl (next A d prev i) []]) []
def tri (i j : Nat) : Nat := (max i j * (max i j + 1))/2 + min i j
namespace Grid
abbrev Row := Nat
def order (r : Row) := r % 32
def zeros (r : Row) := if order r = 29 then 18 else 0
def n (r : Row) := order r - zeros r
def c (r : Row) := (r >>> 19) % 128

def read (r : Row) (i j : Nat) : Int :=
  let b := (r >>> 5) % 128
  let e := (r >>> 12) % 128
  let word := (r >>> (26+b*tri i j)) % (2^b)
  (Int.ofNat word - Int.ofNat (2^(b-1))) * Int.ofNat (2^e)
def d (r : Row) : Int := if (c r) = 0 then 0 else Int.ofNat (2^((c r)-1))
def dot : Nat → List Int → List Int → Int
  | n+1, x::xs, y::ys => x*y + dot n xs ys
  | _, _, _ => 0

def factors (r : Row) : List (List Int) :=
  let g := d r * K
  let s := if d r ≥ 16777216 then 512 else 8
  hint (n r) (read r) (g - g/s)

def fee (r : Row) (i j : Nat) : Int :=
  let h := factors r
  let z := read r i j
  let b := dot (n r) (h[i]?.getD []) (h[j]?.getD [])
  if i = j then ab (z*K-b) else max (ab (z*R-b)) (ab (z*(R+1)-b))

def ordered (r : Row) (i j : Nat) : Int :=
  if i < j then fee r j i else fee r i j

def check (r : Row) : Bool :=
  let ids := List.range (n r)
  ids.all fun i => decide ((ids.map (ordered r i)).sum ≤ d r*K)

end Grid
namespace Window
abbrev Row := Nat
def order (r : Row) := r % 32
def zeros (r : Row) := if order r = 29 then 18 else 0
def n (r : Row) := order r - zeros r
def c (r : Row) := (r >>> 11) % 256

def read (r : Row) (i j : Nat) : Int :=
  let b := (r >>> 5) % 64
  let e := (r >>> 19) % 128
  let w := (r >>> 26) % 8
  let unit := 2^(b-1)
  let word := (r >>> (29+(b+w)*tri i j)) % (2^(b+w))
  let mag := ((unit + word % unit) <<< (e+(word >>> b))) >>> b
  if (word / unit) % 2 = 1 then -(Int.ofNat mag) else Int.ofNat mag
def d (r : Row) : Int := if (c r) = 0 then 0 else Int.ofNat (2^((c r)-1))
def dot : Nat → List Int → List Int → Int
  | n+1, x::xs, y::ys => x*y + dot n xs ys
  | _, _, _ => 0

def factors (r : Row) : List (List Int) :=
  let g := d r * K
  let s := if d r ≥ 16777216 then 512 else 8
  hint (n r) (read r) (g - g/s)

def fee (r : Row) (i j : Nat) : Int :=
  let h := factors r
  let z := read r i j
  let b := dot (n r) (h[i]?.getD []) (h[j]?.getD [])
  if i = j then ab (z*K-b) else max (ab (z*R-b)) (ab (z*(R+1)-b))

def ordered (r : Row) (i j : Nat) : Int :=
  if i < j then fee r j i else fee r i j

def check (r : Row) : Bool :=
  let ids := List.range (n r)
  ids.all fun i => decide ((ids.map (ordered r i)).sum ≤ d r*K)

end Window
namespace FullGrid
abbrev Row := Nat
def order (r : Row) := r % 32
def zeros (_r : Row) : Nat := 0
def n (r : Row) := order r - zeros r
def c (r : Row) := (r >>> 19) % 128

def read (r : Row) (i j : Nat) : Int :=
  let b := (r >>> 5) % 128
  let e := (r >>> 12) % 128
  let word := (r >>> (26+b*tri i j)) % (2^b)
  (Int.ofNat word - Int.ofNat (2^(b-1))) * Int.ofNat (2^e)
def d (r : Row) : Int := if (c r) = 0 then 0 else Int.ofNat (2^((c r)-1))
def dot : Nat → List Int → List Int → Int
  | n+1, x::xs, y::ys => x*y + dot n xs ys
  | _, _, _ => 0

def factors (r : Row) : List (List Int) :=
  let g := d r * K
  let s := if d r ≥ 16777216 then 512 else 8
  hint (n r) (read r) (g - g/s)

def fee (r : Row) (i j : Nat) : Int :=
  let h := factors r
  let z := read r i j
  let b := dot (n r) (h[i]?.getD []) (h[j]?.getD [])
  if i = j then ab (z*K-b) else max (ab (z*R-b)) (ab (z*(R+1)-b))

def ordered (r : Row) (i j : Nat) : Int :=
  if i < j then fee r j i else fee r i j

def check (r : Row) : Bool :=
  let ids := List.range (n r)
  ids.all fun i => decide ((ids.map (ordered r i)).sum ≤ d r*K)

end FullGrid
end N725Fast
