import PrismCut
namespace Thomson.Prism.Route.Fold

theorem noRepeat (l b : List Lane) (h : b.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l b).Nodup := by
  induction l generalizing b with
  | nil => exact (List.reverse_perm b).symm.nodup h
  | cons a l ih =>
    rw [List.eraseDupsBy.loop]
    cases ht : b.any (a == ·) with
    | true => exact ih b h
    | false =>
      apply ih
      refine List.nodup_cons.mpr ⟨?_,h⟩
      intro ha
      have hh : b.any (a == ·) = true :=
        List.any_eq_true.mpr ⟨a,ha,by simp⟩
      exact Bool.false_ne_true (ht.symm.trans hh)
theorem distinct (l : List Thomson.EarlyJet.Price74.Term) :
    (keys l).Nodup := noRepeat _ [] List.nodup_nil

end Thomson.Prism.Route.Fold
#print axioms Thomson.Prism.Route.Fold.distinct
