import Window

set_option Elab.async false
set_option maxHeartbeats 800000
namespace Fast15
open Window Svec FromData

def dot : Nat → List ℤ → List ℤ → ℤ
  | n+1, x::xs, y::ys => x*y + dot n xs ys
  | _, _, _ => 0

def factors (r : Row) : List (List ℤ) :=
  let g := d r * K
  let s := if d r ≥ 16777216 then 512 else 8
  hint (n r) (Window.read r) (g - g/s)

def fee (r : Row) (i j : Nat) : ℤ :=
  let h := factors r
  let z := Window.read r i j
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
      unfold A Window.read tri
      rw [max_comm j.val i.val, min_comm j.val i.val]
    unfold cost
    dsimp only
    rw [hp, hs]
    by_cases h : i = j
    · subst j; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · exact fee_eq r i j

theorem checked (r : Row) (h : check r = true) : Good r := by
  apply Window.checked
  unfold Window.test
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
end Fast15
