import GraphStarSame
import BatchHarmonicView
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
open Finset Thomson.PairModel Thomson.Radix.Mixed Thomson.CapHigh
open Thomson.Solid.Jet (avg3)

theorem sharp : ∀ k : Fin 17, (powers k.val).all (fun t => decide (t.1 ≤ k.val)) = true := by
  decide +kernel
theorem termBound {n : ℕ} (hn : n ≤ 16) {a : ℕ × ℤ} (h : a ∈ powers n) : a.1 ≤ n :=
  of_decide_eq_true (List.all_eq_true.mp (sharp ⟨n, by omega⟩) a h)

def lifted (a b c : ℕ) : Trio.Series :=
  (powers a).flatMap fun i => (powers b).flatMap fun j => (powers c).map fun k =>
    ((i.1,j.1,k.1),i.2*j.2*k.2)

theorem lifted_ok (a b c : ℕ) (h : a+b+c ≤ 16) : Trio.small (lifted a b c) 16 := by
  intro t ht
  simp only [lifted,List.mem_flatMap,List.mem_map] at ht
  obtain ⟨i,hi,j,hj,k,hk,rfl⟩ := ht
  exact le_trans (Nat.add_le_add (Nat.add_le_add (termBound (by omega) hi)
    (termBound (by omega) hj)) (termBound (by omega) hk)) h

def pow3 (a b c : ℕ) : Vec :=
  scaleVec (2^(16-(a+b+c))) (Trio.recordT (lifted a b c))

theorem pow3_value (p : Config) (a b c : ℕ) (h : a+b+c ≤ 16) :
    Thomson.Radix.value (Four.sample p) (pow3 a b c) = (2:ℝ)^16 * avg3 p a b c := by
  have tag : Trio.record (lifted a b c) = Mixed.lift (powers a) (powers b) (powers c) := by
    simp only [Trio.record,lifted,Mixed.lift,List.map_flatMap,List.map_map,Function.comp_def]
  rw [pow3,scaleRead,Trio.readT p _ (lifted_ok _ _ _ h),tag,lift_powers p _ _ _ h]
  push_cast
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  simp only [coordinate,onSites,avg3,mul_one,mul_assoc]

def powFun (a b c : ℕ) (x y z : ℝ) := x^a*y^b*z^c
theorem avg_eq (p : Config) (a b c : ℕ) :
    avg3 p a b c = Thomson.CapHigh.D (TT p) (powFun a b c) / 990 := by
  let f := fun x : T3 => dt p (x.1,x.2.1)^a * dt p (x.1,x.2.2)^b * dt p (x.2.1,x.2.2)^c
  rw [Thomson.CapHigh.D,← sum_filter]
  change avg3 p a b c = (∑ x ∈ triples, powFun a b c (TT p x.2.1 x.1)
      (TT p x.2.2 x.1) (TT p x.2.1 x.2.2)) / 990
  have he : avg3 p a b c = (∑ t ∈ triples, f t)/990 := three_average f
  rw [he]
  refine congrArg (fun z : ℝ => z / 990) (sum_congr rfl fun x _ => ?_)
  rw [TT_symm p x.2.1 x.1,TT_symm p x.2.2 x.1]
  rfl

theorem marginal (p : Config) (a : ℕ) :
    avg3 p a 0 0 = PS (TT p) (fun t => t^a) / 110 := by
  have eq : powFun a 0 0 = (fun x _ _ : ℝ => x^a) := by funext x y z; simp [powFun]
  rw [avg_eq,eq,D_first (TT p) (TT_symm p)]
  ring
end Project
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Project.pow3_value
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Project.marginal
