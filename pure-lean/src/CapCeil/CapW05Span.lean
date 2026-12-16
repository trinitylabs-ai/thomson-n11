import CapCeil.CapW05Add
namespace Thomson.CapFast.W05Span
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def val (rs : List RowZ) (k : ℕ) : ℤ := (rs.map fun r => coeffZ r k).sum
theorem val_app (rs ts : List RowZ) (k : ℕ) :
    val (rs ++ ts) k = val rs k + val ts k := by simp [val]
theorem val_merge (rs : List RowZ) (k : ℕ) :
    val [mergeAllZ 20 rs] k = val rs k := by simp [val, coeffZ_mergeAllZ]

section
variable {s : Scheme} {n t : ℕ} {u w d : ℤ} {c v : ITree RowZ}
  {a : ITree CS3Z} {b : ITree ℤ}
local notation "ev" => evalSpecBlksZ s n t u w d c v a b
def Aligned (actual : Option (List RowZ)) (rs : List RowZ) : Prop :=
  ∃ raw, actual = some raw ∧ ∀ j, val raw j = val rs j
theorem aligned {actual : Option (List RowZ)} {rs : List RowZ}
    (h : actual = some rs) : Aligned actual rs := ⟨rs,h,fun _ => rfl⟩
theorem join {xs ys : List SpecBlk} {p q : List RowZ}
    (hx : Aligned (ev xs []) p) (hy : Aligned (ev ys []) q) :
    Aligned (ev (xs ++ ys) []) (p ++ q) := by
  obtain ⟨xx,ha,he⟩ := hx
  obtain ⟨yy,hb,hf⟩ := hy
  exact ⟨_,W05Add.join ha hb,fun k => by rw [val_app,val_app,he,hf]⟩
theorem castXs {xs ys : List SpecBlk} {p : List RowZ}
    (h : Aligned (ev xs []) p) (e : xs = ys) : Aligned (ev ys []) p := by rw [←e]; exact h
end

section
variable {s : Scheme} {n t : ℕ} {u d m : ℤ} {c v : ITree RowZ}
  {a : ITree CS3Z} {b : ITree ℤ} {lt : ITree (List ℤ)} {sp : BSpec}
local notation "evI" => evalSpecBlkLoopI s n t u d m c v a b lt sp
local notation "evJ" => evalSpecBlkLoopJ s n t u d m c v a b lt sp

theorem extraI {j l i : ℕ} {acc out : List RowZ}
    (h : evI j l i acc = some out) (more : List RowZ) :
    evI j l i (acc ++ more) = some (out ++ more) := by
  induction l generalizing i acc with
  | zero => simpa [evalSpecBlkLoopI] using congrArg (Option.map (· ++ more)) h
  | succ l ih =>
    simp only [evalSpecBlkLoopI, withStrictInt_eq] at h ⊢
    split_ifs at h ⊢ <;> try exact ih h
    all_goals
      cases hz : evalPartsZAux s n t u d c v a b (sp.parts i j) [] with
      | none => simp [hz] at h
      | some er =>
        simp only [hz] at h ⊢
        exact ih h

theorem chainJ {l j : ℕ} {acc out : List RowZ} (h : evJ l j acc = some out)
    (more : List RowZ) (r : ℕ) :
    evJ (l+r) j (acc ++ more) = evJ r (j+l) (out.reverse ++ more) := by
  induction l generalizing j acc with
  | zero =>
    simp only [evalSpecBlkLoopJ,Option.some.injEq] at h
    rw [Nat.zero_add,Nat.add_zero,←h,List.reverse_reverse]
  | succ l ih =>
    simp only [evalSpecBlkLoopJ] at h
    cases hi : evI j (j+1) 0 acc with
    | none => simp [hi] at h
    | some r' =>
      simp only [hi] at h
      rw [Nat.succ_add, evalSpecBlkLoopJ, extraI hi more]
      simpa only [Nat.add_assoc, Nat.add_comm 1 l, Nat.add_succ, Nat.succ_add, Nat.add_zero] using ih h

theorem combineJ {l r j : ℕ} {p q : List RowZ}
    (h : evJ l j [] = some p) (k : evJ r (j+l) [] = some q) :
    evJ (l+r) j [] = some (p ++ q) := by
  have a₁ := chainJ h [] r
  have a₂ := chainJ k p.reverse 0
  simp only [List.nil_append,List.append_nil,Nat.add_zero] at a₁ a₂
  rw [a₁,a₂,evalSpecBlkLoopJ,List.reverse_append,List.reverse_reverse,List.reverse_reverse]

theorem joinJ {l r j : ℕ} {p q : List RowZ}
    (h : Aligned (evJ l j []) p) (k : Aligned (evJ r (j+l) []) q) :
    Aligned (evJ (l+r) j []) (p ++ q) := by
  obtain ⟨xx,ha,he⟩ := h
  obtain ⟨yy,hb,hf⟩ := k
  exact ⟨_,combineJ ha hb,fun i => by rw [val_app,val_app,he,hf]⟩
end

def single (x : Option (List RowZ)) : Option RowZ := x.map (mergeAllZ 20)
theorem compact {x : Option (List RowZ)} {r : RowZ}
    (h : single x = some r) : Aligned x [r] := by
  cases x with
  | none => contradiction
  | some rs =>
    simp only [single,Option.map_some,Option.some.injEq] at h
    exact ⟨rs,rfl,fun k => by rw [←h,val_merge]⟩
theorem liftBlock {s : Scheme} {n t : ℕ} {u w d : ℤ} {c v : ITree RowZ}
    {a : ITree CS3Z} {b : ITree ℤ} {lt : ITree (List ℤ)} {sp : BSpec}
    {N : ℕ} {L : List (List ℤ)} {out : List RowZ}
    (hl : buildLTree N L 0 .leaf = some lt)
    (h : Aligned (evalSpecBlkLoopJ s n t u d (w / D_z) c v a b lt sp N 0 []) out) :
    Aligned (evalSpecBlksZ s n t u w d c v a b [⟨N,L,sp⟩] []) out := by
  obtain ⟨rs,hr,he⟩ := h
  refine ⟨[mergeAllZ 20 rs], ?_, fun k => (val_merge rs k).trans (he k)⟩
  simp [evalSpecBlksZ,hl,hr]
end Thomson.CapFast.W05Span
