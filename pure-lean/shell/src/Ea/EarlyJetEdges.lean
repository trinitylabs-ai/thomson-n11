import EarlyJetFees
namespace Thomson.EarlyJet.Packed
open Packet Finset
noncomputable section
set_option maxHeartbeats 650000

def fold (l : List PairRow) (f : PairRow → ℝ) := (l.map f).sum
def total (f : PairRow → ℝ) := fold data f

theorem fold_plus (l : List PairRow) (f g : PairRow → ℝ) :
    fold l (fun x => f x + g x) = fold l f + fold l g := by
  induction l with
  | nil => simp [fold]
  | cons a l ih =>
    simp only [fold,List.map_cons,List.sum_cons] at *
    rw [ih]; ring

theorem fold_mul (l : List PairRow) (f : PairRow → ℝ) (t : ℝ) :
    fold l (fun x => t * f x) = t * fold l f := by
  induction l with
  | nil => simp [fold]
  | cons a l ih =>
    simp only [fold,List.map_cons,List.sum_cons] at *
    rw [ih,mul_add]

theorem fold_cost (l : List PairRow) (t : ℝ) : fold l (fun _ => t) = (l.length:ℝ)*t := by
  induction l with
  | nil => simp [fold]
  | cons a l ih =>
    simp only [fold,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih]; ring

theorem total_bound (f g : PairRow → ℝ) {d : ℝ} (h : ∀ e ∈ data, g e - d ≤ f e) :
    total g - 55*d ≤ total f := by
  have aux (l : List PairRow) (hl : ∀ e ∈ l, g e - d ≤ f e) :
      fold l g - (l.length:ℝ)*d ≤ fold l f := by
    induction l with
    | nil => simp [fold]
    | cons a l ih =>
      have hh := ih (fun e he => hl e (by simp [he]))
      simp only [fold,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      linarith only [hh,hl a (by simp)]
  simpa only [typing.2,Nat.cast_ofNat] using aux data h

theorem fetch {i j : S} (hij : i < j) : ∃ e ∈ data, e.i=i ∧ e.j=j := by
  have all (x : S) : x ∈ List.finRange 11 := by
    rw [List.finRange]
    exact List.mem_ofFn.mpr ⟨x,rfl⟩
  have hp : (i,j) ∈ pairs :=
    List.mem_flatMap.mpr ⟨i,all i,List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨all j,decide_eq_true hij⟩,rfl⟩⟩
  rw [← typing.1] at hp
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
  exact ⟨e,he,(Prod.mk.inj heq)⟩

theorem edges_data (f : S → S → ℝ) :
    edges univ f = total (fun e => f e.i e.j) := by
  let g : S × S → ℝ := fun t => f t.1 t.2
  have h (l : List S) (i : S) :
      (((l.filter fun j => decide (i < j)).map (Prod.mk i)).map g).sum =
        (l.map fun j => if i < j then f i j else 0).sum := by
    induction l with
    | nil => rfl
    | cons j t ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      by_cases hj : i < j
      · rw [if_pos (decide_eq_true hj),List.map_cons,List.map_cons,List.sum_cons,ih,if_pos hj]
      · rw [if_neg (by simpa using hj),ih,if_neg hj,zero_add]
  have b (l : List S) :
      ((l.flatMap (fun i => ((List.finRange 11).filter fun j => decide (i < j)).map
        (Prod.mk i))).map g).sum =
         (l.map fun i => ∑ j, if i<j then f i j else 0).sum := by
    induction l with
    | nil => rfl
    | cons i t ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,h,ih,List.map_cons,List.sum_cons]
      rw [List.finRange,List.map_ofFn,List.sum_ofFn]
      rfl
  change _ = (data.map (g ∘ (fun e : PairRow => (e.i,e.j)))).sum
  rw [← List.map_map,typing.1,pairs,b,List.finRange,List.map_ofFn,List.sum_ofFn]
  rfl

theorem k_positive (h : Register) {i j : S} (hij : i < j) :
    0 ≤ (k1 i j:ℝ)/zz i j ∧ 0 ≤ (k2 i j:ℝ)/zz i j ∧ 0 ≤ (k3 i j:ℝ)/zz i j := by
  obtain ⟨e,he,rfl,rfl⟩ := fetch hij
  obtain ⟨_,_,_,_,n1,n2,n3,b1,_,b2,_,b3,_,_⟩ := (h.pair e he).1
  have hn {t k : ℤ} (ht : 1 ≤ t) (hn : near (zz e.i e.j) t k) :
      0 ≤ (k:ℝ)/zz e.i e.j := by
    apply div_nonneg _ (zz_pos hij).le
    have hd : 0 ≤ zz e.i e.j := by exact_mod_cast (zz_pos hij).le
    have h0 : 0 ≤ scale*k := by
      have hh := mul_le_mul_of_nonneg_right ht hd
      linarith only [hh,hn.2]
    exact_mod_cast nonneg_of_mul_nonneg_right h0 (show 0 < scale by decide +kernel)
  exact ⟨hn b1 n1,hn b2 n2,hn b3 n3⟩
end
end Thomson.EarlyJet.Packed
