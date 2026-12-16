import CapCeil.CapFast
namespace Thomson.CapFast.NNJoin
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 1200000

section
variable {s : Scheme} {n t : ℕ} {u w d : ℤ} {c v : ITree RowZ}
  {a : ITree CS3Z} {b : ITree ℤ}

local notation "ev" => evalSpecNNsZ s n t u w d c v a b

theorem follow (xs : List (ℚ × List Part)) (acc rest : List RowZ) (ys : List (ℚ × List Part))
    (out : List RowZ) (h : ev xs acc = some out) :
    ev (xs ++ ys) (acc ++ rest) = ev ys (out.reverse ++ rest) := by
  induction xs generalizing acc with
  | nil =>
    simp only [evalSpecNNsZ, Option.some.injEq] at h
    rw [←h, List.reverse_reverse, List.nil_append]
  | cons sb tail ih =>
    rcases sb with ⟨wt, ps⟩
    simp only [List.cons_append,evalSpecNNsZ] at h ⊢
    split_ifs at h with hw
    · rw [if_pos hw]
      cases hx : scaleQ w wt with
      | none => simp [hx] at h
      | some wtZ =>
        cases he : evalPartsZAux s n t u d c v a b ps [] with
        | none => simp [hx, he] at h
        | some er =>
          simp only [hx,he] at h
          exact ih _ h
theorem join {xs ys : List (ℚ × List Part)} {p q : List RowZ}
    (hx : ev xs [] = some p) (hy : ev ys [] = some q) :
    ev (xs ++ ys) [] = some (p ++ q) := by
  have a₁ := follow xs [] [] ys _ hx
  have a₂ := follow ys [] p.reverse [] _ hy
  simp only [List.nil_append, List.append_nil] at a₁ a₂
  rw [a₁, a₂, evalSpecNNsZ, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
theorem castXs {xs ys : List (ℚ × List Part)} {p : List RowZ}
    (h : ev xs [] = some p) (e : xs = ys) : ev ys [] = some p := by rw [←e]; exact h
end

end Thomson.CapFast.NNJoin
