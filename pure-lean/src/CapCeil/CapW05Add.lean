import CapCeil.CapFast
namespace Thomson.CapFast.W05Add
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 1200000

section
variable {s : Scheme} {n t : ℕ} {u w d : ℤ} {c v : ITree RowZ}
  {a : ITree CS3Z} {b : ITree ℤ}

local notation "ev" => evalSpecBlksZ s n t u w d c v a b

theorem follow (xs : List SpecBlk) (acc rest : List RowZ) (ys : List SpecBlk)
    (out : List RowZ) (h : ev xs acc = some out) :
    ev (xs ++ ys) (acc ++ rest) = ev ys (out.reverse ++ rest) := by
  induction xs generalizing acc with
  | nil =>
    simp only [evalSpecBlksZ, Option.some.injEq] at h
    rw [←h, List.reverse_reverse, List.nil_append]
  | cons sb tail ih =>
    simp only [List.cons_append, evalSpecBlksZ] at h ⊢
    cases ht : buildLTree sb.n sb.L 0 .leaf with
    | none => simp [ht] at h
    | some lt =>
      simp only [ht] at h ⊢
      cases hp : evalSpecBlkLoopJ s n t u d (w / D_z) c v a b lt sb.sp sb.n 0 [] with
      | none => simp [hp] at h
      | some ps =>
        simp only [hp] at h ⊢
        exact ih _ h
theorem join {xs ys : List SpecBlk} {p q : List RowZ}
    (hx : ev xs [] = some p) (hy : ev ys [] = some q) :
    ev (xs ++ ys) [] = some (p ++ q) := by
  have a₁ := follow xs [] [] ys _ hx
  have a₂ := follow ys [] p.reverse [] _ hy
  simp only [List.nil_append, List.append_nil] at a₁ a₂
  rw [a₁, a₂, evalSpecBlksZ, List.reverse_append, List.reverse_reverse, List.reverse_reverse]
theorem castXs {xs ys : List SpecBlk} {p : List RowZ}
    (h : ev xs [] = some p) (e : xs = ys) : ev ys [] = some p := by rw [←e]; exact h
end

def guard (s : Scheme) (n : ℕ) (ws : List CS3) (sw : List ℤ)
    (dw dr dl : ℤ) (obj lim : List ℚ) : Bool :=
  decide (0 < dw) && decide (0 < dr) && decide (0 < dl) && (dw % D_z == 0) &&
  decide (max s.maxd (2 * s.h) < 32) && lenEq lim obj &&
  (obj.length == 5 * s.BLK + 4 * TBLK n) && (sw.length == ws.length)
theorem finish {s : Scheme} {n : ℕ} {ws : List CS3}
    {dw tb uw ch u dr dl : ℤ} {sw : List ℤ} {bl : List SpecBlk}
    {nn : List (ℚ × List Part)} {obj lim : List ℚ} {cl : ℚ}
    {c v : ITree RowZ} {a : ITree CS3Z} {b : ITree ℤ} {ps qs : List RowZ}
    (hg : guard s n ws sw dw dr dl obj lim = true)
    (hu : buildAllUniGroups s (max s.maxd (2*s.h)) u ch uw tb 5 .leaf .leaf = some (c,v))
    (hw : buildWTreeZ ws sw 0 .leaf .leaf = some (a,b))
    (hb : evalSpecBlksZ s n (max s.maxd (2*s.h)) u dw dr c v a b bl [] = some ps)
    (hn : evalSpecNNsZ s n (max s.maxd (2*s.h)) u dw dr c v a b nn [] = some qs)
    (ht : tailOKZ (dw*dr) dl ⟨[],[],obj,lim,cl⟩ (mergeAllZ 20 (ps ++ qs)) = true) :
    checkSpecInt s n ws dw tb uw ch u dr dl sw bl nn obj lim cl = true := by
  unfold guard at hg
  unfold checkSpecInt
  dsimp only
  rw [if_pos hg, hu, hw]
  dsimp only
  rw [hb,hn]
  exact ht
end Thomson.CapFast.W05Add
