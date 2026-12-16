import Positive
import Ledger

namespace Thomson.Price13.Block
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500
noncomputable section

def weigh {α : Type} (l : List α) (f : α → ℝ) : ℝ := (l.map f).sum
variable {α β : Type} {s : Bool} {x : Configuration 11}
theorem append_w (a b : List α) (f : α → ℝ) : weigh (a++b) f = weigh a f + weigh b f :=
  by simp [weigh]
theorem flat_w (a : List α) (g : α → List β) (f : β → ℝ) :
    weigh (a.flatMap g) f = weigh a (fun i => weigh (g i) f) := by
  induction a with
  | nil => simp [weigh]
  | cons i l ih =>
    rw [List.flatMap_cons,append_w,ih]; simp only [weigh,List.map_cons,List.sum_cons]
theorem w_eq (a : List α) (f : α → ℝ) :
    weigh a f = ∑ i : Fin a.length, f (a.get i) := by
  conv => lhs; unfold weigh; arg 1; arg 2; rw [← List.ofFn_get a]
  rw [List.map_ofFn,Fin.sum_ofFn]
  rfl
theorem w_cast (a : List α) (f : α → ℤ) :
    (((a.map f).sum:ℤ):ℝ) = weigh a (fun i => (f i:ℝ)) := by
  induction a with
  | nil => simp [weigh]
  | cons i a ih => rw [List.map_cons,List.sum_cons,Int.cast_add,ih]; rfl
theorem w_add (a : List α) (f g : α → ℝ) :
    weigh a (fun i => f i + g i) = weigh a f + weigh a g := by
  rw [w_eq,w_eq,w_eq,Finset.sum_add_distrib]
theorem w_scale (a : List α) (f : α → ℝ) (r : ℝ) :
    weigh a (fun i => r * f i) = r * weigh a f := by
  rw [w_eq,w_eq,Finset.mul_sum]

def evalT (s : Bool) (x : Configuration 11) (u : Token) :=
  series (mixed s u.2.1 u.2.2) (xy x u.1.1 u.1.2)
def capT (s : Bool) (x : Configuration 11) (u : Token) :=
  evalT s x u + (totalShift s u:ℝ)

theorem mix_sym (s : Bool) (a b : ℕ) : mixed s b a = mixed s a b := by
  cases s
  · simp [mixed,globalRow,pairIndex,min_comm b a,max_comm b a]
  · by_cases h : a = b
    · subst b; rfl
    simp [mixed,h,Ne.symm h]

theorem xy_key (x : Configuration 11) (a b : ℕ) :
    xy x (key a b).1 (key a b).2 = xy x a b := by
  rcases le_total a b with ha|hb
  · simp [key,min_eq_left ha,max_eq_right ha]
  · simp only [key,min_eq_right hb,max_eq_left hb,xy]; rw [Thomson.dot_comm]
theorem mix_key (s : Bool) (a b : ℕ) : mixed s (key a b).1 (key a b).2 = mixed s a b := by
  rcases le_total a b with ha|hb
  · simp [key,min_eq_left ha,max_eq_right ha]
  · simpa [key,min_eq_right hb,max_eq_left hb] using mix_sym s a b
theorem eval_token (s : Bool) (x : Configuration 11) (i j a b : ℕ) :
    evalT s x (token i j a b) = series (mixed s a b) (xy x i j) := by
  unfold evalT token
  rw [xy_key,mix_key]
theorem shift_token (s : Bool) (i j a b : ℕ) : totalShift s (token i j a b) =
    if a = b then rowSum (spread s) else 0 := by
  unfold totalShift token
  rcases le_total a b with ha|hb
  · simp [key,min_eq_left ha,max_eq_right ha]
  · simp [key,min_eq_right hb,max_eq_left hb,show (b = a) ↔ (a = b) from eq_comm]

theorem series_one (r : List ℤ) : series r 1 = (rowSum r:ℝ) := by
  rw [rowSum,w_cast]; simp [weigh,series,leg_one_eq]
theorem row_range (r : List ℤ) (h : r.length = 8) : (rowSum r:ℝ) =
    ∑ k ∈ range 8, (r.getD k 0:ℝ) := by
  rw [rowSum,w_cast,h,weigh,Thomson.CapHigh.lsum_range]
theorem spread_ok (s : Bool) {k : ℕ} (h : k < 8) : (0:ℝ) ≤ (spread s).getD k 0 := by
  have hs : 0 ≤ (spread s).getD k 0 := by
    cases s
    · exact positive_shifts.1 k h
    · exact positive_shifts.2 k h
  exact_mod_cast hs

theorem atom_bound (hx : OnUnitSphere x) (i j : Key) (hi : i.2 < profile s) (hj : j.2 < profile s) :
    (∑ k ∈ range 8, (basis s k i.2 j.2:ℝ)*leg (k+1) (xy x i.1 j.1)) ≤
    capT s x (token i.1 j.1 i.2 j.2) := by
  rw [capT,eval_token,shift_token,series,(lengths s).2 _ hi _ hj,Thomson.CapHigh.lsum_range]
  by_cases eq : i.2 = j.2
  · rw [if_pos eq,row_range _ (lengths s).1,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hl := mem_range.mp hk
    have hleg : leg (k+1) (xy x i.1 j.1) ≤ 1 :=
      leg_le (by omega) _ _ (Sectors.unit_dot hx _) (Sectors.unit_dot hx _)
    simp only [basis,if_pos eq,Int.cast_add,add_mul]
    exact add_le_add (le_refl _) (mul_le_of_le_one_right (spread_ok s hl) hleg)
  · simp only [if_neg eq,basis,add_zero,Int.cast_zero,le_refl]

theorem member_sum (g : Group) (hg : ∀ i ∈ g, i.2 < profile s) (hx : OnUnitSphere x) :
    0 ≤ weigh (atoms g) (capT s x) := by
  rw [atoms,flat_w,w_eq]
  let site := fun i : Fin g.length => x (node (g.get i).1)
  let ty := fun i : Fin g.length => (g.get i).2
  have hs : ∀ i, dot (site i) (site i) = 1 := fun i => Sectors.unit_dot hx _
  have hty : ∀ i, ty i < profile s := fun i => hg _ (List.get_mem _ _)
  have pos (k : ℕ) (hk : k ∈ range 8) :
      0 ≤ ∑ i, ∑ j, (basis s k (ty i) (ty j):ℝ)*leg (k+1) (dot (site i) (site j)) := by
    have hh := price_blocks k (mem_range.mp hk) site hs
    cases s
    · exact hh.1 ty hty
    · exact hh.2 ty hty
  have b := Finset.sum_nonneg pos
  rw [Finset.sum_comm] at b
  refine b.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_comm]
  conv => rhs; unfold weigh; rw [List.map_map]
  change _ ≤ weigh g (fun j => capT s x (token (g.get i).1 j.1 (g.get i).2 j.2))
  rw [w_eq]
  exact Finset.sum_le_sum fun j _ => atom_bound hx (g.get i) (g.get j) (hty i) (hty j)

theorem all_sum (gs : List Group) (hg : ∀ g ∈ gs, ∀ i ∈ g, i.2 < profile s)
    (hx : OnUnitSphere x) : 0 ≤ weigh (gs.flatMap atoms) (capT s x) := by
  rw [flat_w,w_eq]
  exact Finset.sum_nonneg fun i _ => member_sum _ (hg _ (List.get_mem _ _)) hx

theorem diag_eq (s : Bool) (g : Group) (hx : OnUnitSphere x) :
    weigh (diag g) (evalT s x) = weigh (diag g) fun u => (totalDiag s u:ℝ) := by
  unfold diag weigh
  rw [List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,totalDiag,evalT,token,key,min_self,max_self,xy,Sectors.unit_dot hx,series_one]

end
end Thomson.Price13.Block
#print axioms Thomson.Price13.Block.all_sum
