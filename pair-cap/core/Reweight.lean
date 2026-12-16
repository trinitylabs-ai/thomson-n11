import PairModelIdealChunk
/- One previously checked permutation schedule works for arbitrary multiplier vectors.
No assumption on the lengths: omitted tail rows simply have price zero. -/
namespace Thomson.Radix.Ideal
def reweight : List Job → List Int → List Job
  | xs, [] => []
  | [], _::_ => []
  | x::xs, c::cs => (x.1,c,x.2.2)::reweight xs cs

theorem reweight_ok {xs : List Job} (h : validRows xs = true) (cs : List Int) :
    validRows (reweight xs cs) = true := by
  induction xs generalizing cs with
  | nil => cases cs <;> rfl
  | cons j xs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [validRows,List.all_cons,Bool.and_eq_true] at h
      rw [reweight,validRows,List.all_cons,Bool.and_eq_true]
      exact ⟨h.1, ih h.2 cs⟩
end Thomson.Radix.Ideal
#print axioms Thomson.Radix.Ideal.reweight_ok
