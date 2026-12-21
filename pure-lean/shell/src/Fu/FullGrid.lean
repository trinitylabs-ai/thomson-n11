import Pad
import FromData
set_option Elab.async false
namespace FullGrid
open Svec FromData LocalPSD

abbrev Row := Nat
def order (r : Row) := r % 32
def zeros (_r : Row) : Nat := 0
def n (r : Row) := order r - zeros r
def c (r : Row) := (r >>> 19) % 128

def read (r : Row) (i j : Nat) : ℤ :=
  let b := (r >>> 5) % 128
  let e := (r >>> 12) % 128
  let word := (r >>> (26+b*tri i j)) % (2^b)
  (Int.ofNat word - Int.ofNat (2^(b-1))) * Int.ofNat (2^e)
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
end FullGrid



set_option Elab.async false
set_option maxHeartbeats 800000
namespace FastFullGrid
open FullGrid Svec FromData

def dot : Nat → List ℤ → List ℤ → ℤ
  | n+1, x::xs, y::ys => x*y + dot n xs ys
  | _, _, _ => 0

def factors (r : Row) : List (List ℤ) :=
  let g := d r * K
  let s := if d r ≥ 16777216 then 512 else 8
  hint (n r) (FullGrid.read r) (g - g/s)

def fee (r : Row) (i j : Nat) : ℤ :=
  let h := factors r
  let z := FullGrid.read r i j
  let b := dot (n r) (h[i]?.getD []) (h[j]?.getD [])
  if i = j then |z*K-b| else max |z*R-b| |z*(R+1)-b|

def ordered (r : Row) (i j : Nat) : ℤ :=
  if i < j then fee r j i else fee r i j

def check (r : Row) : Bool :=
  let ids := List.range (n r)
  ids.all fun i => decide ((ids.map (ordered r i)).sum ≤ d r*K)

theorem dot_eq (k : Nat) (xs ys : List ℤ) :
    dot k xs ys = total (fun t : Fin k => xs[t.val]?.getD 0 * ys[t.val]?.getD 0) := by
  induction k generalizing xs ys with
  | zero => simp [total,dot]
  | succ k ih =>
    cases xs <;> cases ys <;>
      simp [dot,total,List.finRange_succ,List.map_map,Function.comp_def,Fin.val_succ]
    exact ih _ _

theorem fee_eq (r : Row) (i j : Fin (n r)) : fee r i.val j.val = cost (A r) (L r) i j := by
  unfold fee cost prod L A useHint
  dsimp only
  rw [dot_eq]
  simp only [← Fin.ext_iff, factors]

theorem ordered_eq (r : Row) (i j : Fin (n r)) : ordered r i.val j.val = cost (A r) (L r) i j := by
  unfold ordered
  split
  · rw [fee_eq]
    have hp : prod (L r) j i = prod (L r) i j := by
      unfold prod
      congr 1
      funext t
      exact mul_comm _ _
    have hs : A r j i = A r i j := by
      unfold A FullGrid.read tri
      rw [max_comm j.val i.val, min_comm j.val i.val]
    unfold cost
    dsimp only
    rw [hp, hs]
    by_cases h : i = j
    · subst j; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · exact fee_eq r i j

theorem checked (r : Row) (h : check r = true) : Good r := by
  apply FullGrid.checked
  unfold FullGrid.test
  apply decide_eq_true
  intro i
  have hi : ((List.range (n r)).map (ordered r i.val)).sum ≤ d r * K :=
    of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  have hids : (List.finRange (n r)).map Fin.val = List.range (n r) := by
    apply List.ext_getElem <;> simp
  rw [← hids, List.map_map] at hi
  unfold total
  change ((List.finRange (n r)).map (fun j => ordered r i.val j.val)).sum ≤ d r * K at hi
  simp only [ordered_eq] at hi
  exact hi

theorem bundle (xs : List Row) (h : xs.all check = true) : ∀ r ∈ xs, Good r :=
  fun r hr => checked r (List.all_eq_true.mp h _ hr)

#print axioms checked
#print axioms bundle
end FastFullGrid
