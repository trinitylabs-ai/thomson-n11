import PrismCutKeys
/-! Only ten weakly sorted words of length two and twenty of length three
can occur. This fact is proved for every Local instead of evaluating the
same sorting expression separately for 55 inputs. -/
namespace Thomson.Prism.Route.Fold
open Thomson.EarlyJet.Price74
set_option maxHeartbeats 3200000
set_option maxRecDepth 5800

def atlas : List Lane := [[0,0],[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,1],[0,1,1],[0,1,2],[0,1,3],[0,2],[0,2,2],[0,2,3],[0,3],[0,3,3],[1,1],[1,1,1],[1,1,2],[1,1,3],[1,2],[1,2,2],[1,2,3],[1,3],[1,3,3],[2,2],[2,2,2],[2,2,3],[2,3],[2,3,3],[3,3],[3,3,3]]
theorem card {xs ys : List Lane} (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx : x ∈ ys := hs List.mem_cons_self
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have hh : xs ⊆ ys.erase x := by
      intro a h
      have hne : a ≠ x := fun e => ha (e ▸ h)
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem x h))
    rw [(List.perm_cons_erase hx).length_eq,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (ih hn hh)

def clipped (k : Nat) : Fin 4 := ⟨min 3 k,by omega⟩
def shape (a b c d : Nat) : Lane :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2 ++ List.replicate d 3
theorem catalog : ∀ a b c d : Fin 4, 2 ≤ a.val + b.val + c.val + d.val →
    (shape a.val b.val c.val d.val).take 3 ∈ atlas := by decide +kernel

private theorem app {x y w z : Lane} (h : x = y) (k : w = z) : x ++ w = y ++ z := by
  rw [h,k]
private theorem rep {i : Fin 4} {a b : Nat} (h : a = b) :
    List.replicate a i = List.replicate b i := by rw [h]

theorem shape_clip (a b c d : Nat) :
    (shape (clipped a) (clipped b) (clipped c) (clipped d)).take 3 =
    (shape a b c d).take 3 := by
  simp only [shape,clipped,List.take_append,List.take_replicate,List.length_append,
    List.length_replicate]
  simp only [List.append_assoc]
  refine app ?_ (app ?_ (app ?_ ?_)) <;> apply rep <;> omega
theorem key_in {t : Term} (h : allowed t = true) : (letters t).take 3 ∈ atlas := by
  have h' := (of_decide_eq_true h).1
  change 2 ≤ t.a + t.b + t.c + t.d at h'
  change (shape t.a t.b t.c t.d).take 3 ∈ atlas
  rw [← shape_clip]
  exact catalog _ _ _ _ (by simp only [clipped]; omega)

theorem lanes (p : Local) : (keys (p.terms.filter allowed)).length ≤ 30 := by
  have h : keys (p.terms.filter allowed) ⊆ atlas := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
    exact key_in (List.mem_filter.mp ht).2
  exact Nat.le_trans (card (distinct _) h) (by decide +kernel : atlas.length ≤ 30)
end Thomson.Prism.Route.Fold
#print axioms Thomson.Prism.Route.Fold.lanes
