import GraphStarPower
import GraphStarOrdered
import GraphStarSeries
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

namespace Project
open Finset Thomson.PairModel Thomson.CapHigh
open Thomson.Solid Thomson.Solid.Jet
open Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex

def collapse (a b c : ℕ) :=
  scaleVec 9 (pow3 a b c) ++ pow3 (b+c) 0 0 ++ pow3 (a+c) 0 0

theorem collapse_ok {p : Config} (hs : OnUnitSphere p) (a b c : ℕ) (h : a+b+c ≤ 16) :
    (1100:ℝ)*Thomson.Radix.value (Four.sample p) (collapse a b c) =
      (2:ℝ)^16 * Jet.physical p (fun z => z.p^a * z.q^b * z.v^c) := by
  rw [collapse,eval_app,eval_app,scaleRead,pow3_value _ _ _ _ h,
    pow3_value _ (b+c) 0 0 (by omega),pow3_value _ (a+c) 0 0 (by omega),
    avg_eq, marginal, marginal]
  have hprice := sumTriple hs (powFun a b c)
  dsimp only [charge3,powFun,one_pow,mul_one,one_mul] at hprice
  simp only [powFun,pow_add] at hprice ⊢
  rw [hprice]
  push_cast
  ring

def triangle (i h : ℕ) (z : Entry4) :=
  if z.1 = i then scaleVec z.2.2.2.2 (collapse z.2.1 z.2.2.1 (z.2.2.2.1+h)) else []

def atomCode (l i h : ℕ) := onePass ((expansion l).flatMap (triangle i h))

theorem valTriangle {p : Config} (hs : OnUnitSphere p) (l i h : ℕ) (hl : l+h ≤ 16)
    (z : Entry4) (hz : z ∈ expansion l) :
    (1100:ℝ)*Thomson.Radix.value (Four.sample p) (triangle i h z) =
    (2:ℝ)^16 * Jet.physical p (fun q => piece q i h z) := by
  have hz' := (valid l z hz).2
  unfold triangle
  by_cases he : z.1 = i
  · simp only [piece,if_pos he,scaleRead]
    have eq := collapse_ok hs z.2.1 z.2.2.1 (z.2.2.2.1+h) (by omega)
    have ra : (fun q : Six => (z.2.2.2.2:ℝ) * q.p^z.2.1 * q.q^z.2.2.1 * q.v^(z.2.2.2.1+h)) =
        (fun q => (z.2.2.2.2:ℝ) * (q.p^z.2.1 * q.q^z.2.2.1 * q.v^(z.2.2.2.1+h))) :=
      funext fun q => by ring
    rw [ra,phy_mul]
    linear_combination (z.2.2.2.2:ℝ) * eq
  · simp [he,piece,Thomson.Radix.value,Jet.physical]

theorem atom_value {p : Config} (hs : OnUnitSphere p) (l i h : ℕ)
    (hl : l+h ≤ 16) (hi : i ≤ 16) :
    (1100:ℝ)*Thomson.Radix.value (Four.sample p) (atomCode l i h) =
      (2:ℝ)^16 * Jet.physical p (couple false l (atom l 0) (atom i h)) := by
  rw [atomCode,one_val]
  have e : couple false l (atom l 0) (atom i h) = fun z => ((expansion l).map (piece z i h)).sum :=
    funext fun z => atom_entry z l i h (by omega) hi
  rw [e]
  generalize he : expansion l = xs
  have hv (z : Entry4) (hz : z ∈ xs) := valTriangle hs l i h hl z (he.symm ▸ hz)
  clear he
  induction xs with
  | nil => simp [Thomson.Radix.value,Jet.physical]
  | cons z xs ih =>
    simp only [List.flatMap_cons,eval_app,List.map_cons,List.sum_cons,phy_plus,mul_add]
    rw [hv z (List.mem_cons_self ..),ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))]
end Project
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Project.atom_value
