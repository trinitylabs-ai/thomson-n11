import GraphStarCharts
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Trio
def small (v : Series) (n : ℕ) := ∀ t ∈ v, t.1.1+t.1.2.1+t.1.2.2 ≤ n

theorem scaleBound {n : ℕ} {v : Series} (c : ℤ) (h : small v n) : small (boost c v) n := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact h x hx

theorem prodBound {m n : ℕ} {a b : Series} (h : small a m) (g : small b n) :
    small (prod a b) (m+n) := by
  intro t ht
  obtain ⟨x,hx,xt⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hy,yt⟩ := List.mem_flatMap.mp xt
  refine scaleBound _ ?_ _ yt
  intro u hu
  obtain ⟨i,hi,ui⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hj,uj⟩ := List.mem_flatMap.mp ui
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp uj
  have bound (l r : ℕ) (a : ℕ × ℤ) (ha : a ∈ Thomson.Radix.Curve.products l r) :
      a.1 ≤ l+r := by
    simp only [Thomson.Radix.Curve.products,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact le_rfl
    · dsimp; split <;> omega
  have w1 := bound _ _ _ hi
  have w2 := bound _ _ _ hj
  have w3 := bound _ _ _ hk
  have w4 := h _ hx
  have w5 := g _ hy
  change i.1+j.1+k.1 ≤ m+n
  omega

def cost : Family → ℕ
 | .unit => 0
 | .edge => 2
 | .gram => 3
 | .cap => 1

theorem maxCost (f : Family) : small (coefficient f) (cost f) := by
  cases f <;> simp [small,coefficient,cost]

def get (i j : ℕ) := ((chart i)[j]?).getD []
theorem getBound {i : ℕ} (hi : i ∈ indices) (j : ℕ) : small (get i j) (chartDegree i) := by
  have he := List.all_eq_true.mp degrees _ hi
  by_cases hj : j < (chart i).length
  · rw [get,List.getElem?_eq_getElem hj,Option.getD_some]
    intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp he _ (List.getElem_mem hj)) a ha)
  · simp [get,List.getElem?_eq_none (Nat.le_of_not_lt hj),small]

theorem fits (i : ℕ) (hi : i ∈ indices) :
    cost (Global.fam i) + (chartDegree i + chartDegree i) ≤ 16 := by
  have ok : indices.all (fun j => decide
      (cost (Global.fam j) + (chartDegree j + chartDegree j) ≤ 16)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok _ hi)

def cell (i j k : ℕ) := record (both (Global.fam i) (get i) j k)
theorem cellCol {p : Config} (hp : physical p Face725) (i : ℕ) (hi : i ∈ indices) :
    Columns (fun j k => Thomson.Radix.value (Thomson.Radix.Mixed.arg p) (cell i j k)) := by
  refine cones hp (Global.fam i) (get i) ?_
  intro j k
  refine List.all_eq_true.mpr ?_
  intro t ht
  have q := prodBound (maxCost (Global.fam i)) (prodBound (getBound hi j) (getBound hi k)) t ht
  have hl := fits i hi
  exact decide_eq_true (by omega)

def cone (i : ℕ) (b : GlobalGram.Block) (num den : ℕ) :=
  contract (readGlobal b) (cell i) num (32000000*den)

theorem sosPrice {p : Config} (hp : physical p Face725) (i : ℕ) (hi : i ∈ indices)
    (b : GlobalGram.Block) (h : GlobalGram.check b = true) (num den : ℕ) :
    0 ≤ Thomson.Radix.Collection.price (Thomson.Radix.Mixed.arg p) (cone i b num den) :=
  contracted _ _ _ _ _ (certGlobal h) (cellCol hp i hi)
end Trio
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Trio.cellCol
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Trio.sosPrice
