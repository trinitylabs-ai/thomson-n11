import PairModelRouteBill

/- Orbit labels depend only on patch positions and dimensions.
   The vector of coefficients and both numerical obligations stay local. -/
namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve Thomson.Radix.Ideal

def footprint (u : Sheet) : List (Powers × List Nat) :=
  u.map fun p => (p.1, p.2.map List.length)

private theorem translate {u v : Stream} (p : Powers)
    (h : u.map Prod.fst = v.map Prod.fst) :
    (times' p u).map Prod.fst = (times' p v).map Prod.fst := by
  have e := congrArg (List.map (times p)) h
  simpa only [times', List.map_map, Function.comp_def] using e

private theorem linear (w a n x y : Nat) :
    (seg' w a n x).map Prod.fst = (seg' w a n y).map Prod.fst := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [seg',List.map_cons]
    exact congrArg (List.cons _) (translate _ (ih _ _))

private theorem strip (w a n : Nat) (u v : List Nat) (h : u.length = v.length) :
    (strip' w a n u).map Prod.fst = (strip' w a n v).map Prod.fst := by
  induction u generalizing n v with
  | nil => cases v <;> simp_all [strip']
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [strip',List.map_append,linear w a n x y]
      exact congrArg (List.append _) (translate _ (ih _ _ h))

private theorem crop (w a n : Nat) (u v : Kron.Crop)
    (h : u.map List.length = v.map List.length) :
    (box' w a n u).map Prod.fst = (box' w a n v).map Prod.fst := by
  induction u generalizing n v with
  | nil => cases v <;> simp_all [box']
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [box',List.map_append,strip w a n x y h.1]
      exact congrArg (List.append _) (translate _ (ih _ _ h.2))

private theorem positions (s : Sieve.Job) (u v : Sheet) (h : footprint u = footprint v) :
    (visible s u).map Prod.fst = (visible s v).map Prod.fst := by
  unfold footprint at h
  induction u generalizing v with
  | nil => cases v <;> simp_all [visible]
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨k,r⟩ := x
      obtain ⟨l,t⟩ := y
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,eq⟩,hs⟩ := h
      have e := ih ys hs
      unfold visible at e ⊢
      simp only [List.flatMap_cons,List.map_append,e]
      exact congrArg (fun a => a ++ _) (translate k (crop s.w s.a _ r t eq))

private theorem by_slot (k : Nat) (u v : Stream)
    (h : u.map Prod.fst = v.map Prod.fst) : book k u = book k v := by
  induction u generalizing k v with
  | nil => cases v <;> simp_all [book]
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [book,h.1,ih _ ys h.2]

theorem transferSlots {s : Sieve.Job} {u v : Sheet} {k : Nat}
    (prev : book k (visible s u) = true) (layout : footprint u = footprint v) :
    book k (visible s v) = true :=
  (by_slot k _ _ (positions s u v layout)).symm.trans prev

#print axioms transferSlots
end Thomson.DigitRoute
