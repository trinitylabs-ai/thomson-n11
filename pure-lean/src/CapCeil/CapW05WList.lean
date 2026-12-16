import CapCeil.CapWFast
namespace Thomson.CapFast.W05WList
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
variable {t : ITree CS3Z} {s : ITree ℤ}
local notation "good" => checkWSpecsZAux t s

private theorem step {w : CS3} {a : WSpecZ} {i : ℕ}
    {ws xs : List CS3} {as ys : List WSpecZ}
    (h : good (w :: ws) (a :: as) i = true)
    (f : good ws as (i+1) = true → good xs ys (i+1) = true) :
    good (w :: xs) (a :: ys) i = true := by
  cases a with
  | plain e =>
    simp only [checkWSpecsZAux, withStrictNat_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1,f h.2⟩
  | nrmExpr e =>
    simp only [checkWSpecsZAux] at h ⊢
    split_ifs at h ⊢ <;> try contradiction
    cases ha : t.getOpt i with
    | none => simp [ha] at h
    | some wz =>
      cases hb : s.getOpt i with
      | none => simp [ha,hb] at h
      | some sc =>
        cases hc : evalPExprZ t s e with
        | none => simp [ha,hb,hc] at h
        | some pe =>
          obtain ⟨ez, Se⟩ := pe
          simp only [ha,hb,hc,withStrictNat_eq,Bool.and_eq_true] at h ⊢
          exact ⟨h.1,f h.2⟩
theorem join {ws xs : List CS3} {as ys : List WSpecZ} {i : ℕ}
    (a : good ws as i = true) (b : good xs ys (i+ws.length) = true) :
    good (ws ++ xs) (as ++ ys) i = true := by
  induction ws generalizing as i with
  | nil =>
    cases as with
    | nil => simpa using b
    | cons => contradiction
  | cons w ws ih =>
    cases as with
    | nil => simp [checkWSpecsZAux] at a
    | cons u us =>
      simp only [List.cons_append]
      apply step a
      intro h
      apply ih h
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ws.length] using b
theorem finish {W xs : List CS3} {ds : List ℤ} {as ys : List WSpecZ}
    (h : buildWTreeZ W ds 0 .leaf .leaf = some (t,s))
    (g : good xs ys 0 = true) (a : xs = W) (b : ys = as) :
    checkWSpecsZ W ds as = true := by
  rw [checkWSpecsZ,h]
  simpa only [a,b] using g
end Thomson.CapFast.W05WList
