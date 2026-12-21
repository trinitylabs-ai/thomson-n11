import Pad
import FromData
set_option Elab.async false
namespace Window
open Svec FromData LocalPSD

abbrev Row := Nat
def order (r : Row) := r % 32
def zeros (r : Row) := if order r = 29 then 18 else 0
def n (r : Row) := order r - zeros r
def c (r : Row) := (r >>> 11) % 256

def read (r : Row) (i j : Nat) : ℤ :=
  let b := (r >>> 5) % 64
  let e := (r >>> 19) % 128
  let w := (r >>> 26) % 8
  let unit := 2^(b-1)
  let word := (r >>> (29+(b+w)*tri i j)) % (2^(b+w))
  let mag := ((unit + word % unit) <<< (e+(word >>> b))) >>> b
  if (word / unit) % 2 = 1 then -(Int.ofNat mag) else Int.ofNat mag
def d (r : Row) : ℤ := if (c r) = 0 then 0 else Int.ofNat (2^((c r)-1))
def A (r : Row) (i j : Fin (n r)) := read r i.val j.val
def L (r : Row) : Fin (n r) → Fin (n r) → ℤ :=
  let g := d r * K
  let s := if d r ≥ 16777216 then 512 else 8
  useHint (hint (n r) (read r) (g - g / s))
def test (r : Row) : Bool := decide (∀ i, total (cost (A r) (L r) i) ≤ d r * K)

def Good (r : Row) : Prop := ∀ x : Fin ((n r) + (zeros r)) → ℝ,
  0 ≤ quad (Pad.mat (zeros r) (phys (A r))) x +
    ∑ i, Pad.vec (zeros r) (fun _ : Fin (n r) => (d r : ℝ) / Q) i * x i ^ 2

theorem checked (r : Row) (h : test r = true) : Good r := by
  have symm : ∀ i j, A r i j = A r j i := by
    intro i j
    unfold A read tri
    rw [max_comm i.val j.val, min_comm i.val j.val]
  exact Pad.lift _ _ _ (sound (A r) (L r) (fun _ => d r) symm (of_decide_eq_true h))

theorem bundle (xs : List Row) (h : xs.all test = true) : ∀ r ∈ xs, Good r :=
  fun r hr => checked r (List.all_eq_true.mp h _ hr)

#print axioms checked
#print axioms bundle
end Window
