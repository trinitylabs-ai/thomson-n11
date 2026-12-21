import GraphStarGeometry
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

open Thomson.Label725
abbrev Pin := Fin 29
def rail (p : Config) (n : ℕ → Dir) (i : Pin) := point p n (axisOf i.val)
def pin (i : ℕ) : Pin := ⟨i%29,Nat.mod_lt _ (by decide)⟩
def link (i j : Pin) : Digit := ⟨32*i.val+j.val,by omega⟩

theorem read_link (p : Config) (n : ℕ → Dir) (i j : Pin) :
    atDigit p n (link i j) = dot (rail p n i) (rail p n j) := by
  have lo : (link i j).val / 32 = i.val := by unfold link; dsimp; omega
  have hi : (link i j).val % 32 = j.val := by unfold link; dsimp; omega
  simp only [atDigit,letter,lo,hi,rail]

theorem rail_unit {p : Config} {n : ℕ → Dir} (hp : physical p Face725) (hn : fit p n)
    (i : Pin) : dot (rail p n i) (rail p n i) = 1 := by
  unfold rail
  cases axisOf i.val with
  | site k => simpa only [point,Thomson.dot,pow_two] using hp.1 k
  | normal f => exact (hn f).1

def anchorPin (f : ℕ) : Pin := ⟨(face f).1.val, by omega⟩
def shared (i j : Pin) : Pin :=
  if 11 ≤ j.val ∧
      (i.val = (face (j.val-11)).2.1.val ∨ i.val = (face (j.val-11)).2.2.val)
  then anchorPin (j.val-11) else i

theorem incident {p : Config} {n : ℕ → Dir} (hn : fit p n) (i j : Pin) :
    dot (rail p n (shared i j)) (rail p n j) = dot (rail p n i) (rail p n j) := by
  unfold shared
  split
  next h =>
    have hi : i.val < 11 := by rcases h.2 with h|h <;> omega
    have h1 : rail p n j = n (j.val-11) := by simp [rail,axisOf,not_lt.mpr h.1,point]
    have h2 : rail p n i = p ⟨i.val,hi⟩ := by simp [rail,axisOf,hi,point]
    have h3 : rail p n (anchorPin (j.val-11)) = p (face (j.val-11)).1 := by
      simp [rail,anchorPin,axisOf,point]
    rw [h1,h2,h3,Thomson.dot_comm,Thomson.dot_comm _ (n _)]
    rcases h.2 with he|he
    · rw [show (⟨i.val,hi⟩ : Vertex) = (face (j.val-11)).2.1 from Fin.ext he]
      exact (hn _).2.2.1.symm
    · rw [show (⟨i.val,hi⟩ : Vertex) = (face (j.val-11)).2.2 from Fin.ext he]
      exact (hn _).2.2.2.1.symm
  next => rfl

def jointW (i j : Pin) : Word :=
  if i = j then [] else [link (shared (min i j) (max i j)) (max i j)]

theorem joint_read {p : Config} {n : ℕ → Dir} (hp : physical p Face725) (hn : fit p n)
    (i j : Pin) : wordValue p n (jointW i j) = dot (rail p n i) (rail p n j) := by
  unfold jointW
  by_cases h : i = j
  · subst j
    simp [wordValue,rail_unit hp hn]
  · simp only [if_neg h,wordValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,read_link,incident hn]
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,Thomson.dot_comm]

def leg (w : Word) : ℕ → Poly
  | 1 => [(w,8)]
  | 2 => [(w++w,12),([],-4)]
  | 3 => [(w++w++w,20),(w,-12)]
  | 4 => [(w++w++w++w,35),(w++w,-30),([],3)]
  | _ => []

theorem leg_val (p : Config) (n : ℕ → Dir) (w : Word) (l : ℕ)
    (a : 1 ≤ l) (b : l ≤ 4) :
    readPoly p n (leg w l) = 8 * (Thomson.Cap55.Pl (wordValue p n w) l).1 := by
  have hz : wordValue p n [] = 1 := rfl
  interval_cases l <;> simp only [leg,readPoly,words_append,hz,Thomson.Cap55.Pl] <;>
    push_cast <;> norm_num <;> ring

def jointV (l i j : ℕ) := post (leg (jointW (pin i) (pin j)) l)
theorem jointCol {p : Config} {n : ℕ → Dir} (hp : physical p Face725) (hn : fit p n)
    (s : Scale) (l : ℕ) (hl : 1 ≤ l ∧ l ≤ 4) :
    Columns (fun i j => Thomson.Radix.value (applySlot (routed s) p n) (jointV l i j)) := by
  have h := zonal l (by omega) (fun i => rail p n (pin i)) (fun _ => rail_unit hp hn _)
  refine (h.times (by norm_num : (0:ℝ) ≤ 8)).transport ?_
  intro i j
  rw [jointV,post_ok,leg_val _ _ _ _ hl.1 hl.2,joint_read hp hn]
  rfl

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.jointCol
