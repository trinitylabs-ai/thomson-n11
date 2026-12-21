import GraphStarPower
import GraphStarFace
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
open Thomson.PairModel Finset Thomson.CapHigh
open Thomson.Solid.Jet (avg3)

def sites (a b c : ℕ) : Vec :=
  (List.finRange 11).flatMap fun i => (List.finRange 11).flatMap fun j =>
    (List.finRange 11).flatMap fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then [(key (tripleWord i j k a b c),1)] else []

theorem sites_read (s : Scale) (p : Config) (n : ℕ → Dir) (a b c : ℕ) :
    Thomson.Radix.value (applySlot (routed s) p n) (sites a b c) =
      990 * avg3 p a b c := by
  let f := fun x : T3 => dt p (x.1,x.2.1)^a * dt p (x.1,x.2.2)^b * dt p (x.2.1,x.2.2)^c
  have he : avg3 p a b c = (∑ t ∈ triples, f t)/990 := three_average f
  rw [he,mul_div_cancel₀ _ (by norm_num : (990:ℝ) ≠ 0)]
  simp only [sites,List.finRange,vector_sum,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    triples,sum_filter,Fintype.sum_prod_type,dst]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_)))
  split
  · simp only [Thomson.Radix.value,Int.cast_one,one_mul,add_zero,read_key,triple_value]
    rfl
  · rfl

def payoff (v : ℤ) (d a b c : ℕ) : Arm := (990*d,scaleVec v (onePass (sites a b c)))
def rebate (v : ℤ) (d a b c : ℕ) : Arm := (2^16*d,scaleVec v (pow3 a b c))

theorem equivalent (s : Scale) (p : Config) (n : ℕ → Dir) (a b c : ℕ)
    (h : a+b+c ≤ 16) (v : ℤ) (d : ℕ) :
    Thomson.Radix.Collection.price (applySlot (routed s) p n) (payoff v d a b c) =
    Thomson.Radix.Collection.price (Four.sample p) (rebate v d a b c) := by
  simp only [Thomson.Radix.Collection.price,payoff,rebate,scaleRead,one_val,sites_read,pow3_value p a b c h]
  push_cast
  by_cases h0 : d = 0
  · simp [h0]
  · field_simp <;> ring
end Project
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Project.equivalent
