import GraphStarCombineTail
import GraphStarLift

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
open Finset ExactSoc Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
open Thomson.Graph18.Joined.CorridorQ.Physical725.Star (ChannelRow)

def cross (c : ChannelRow) (t : Tail) :=
  (List.range c.t.A.n).flatMap fun k => scaleVec (Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.W c t k)
    (atomCode c.t.l (k/c.t.q) (k%c.t.q))

def receipt (c : ChannelRow) (t : Tail) : Vec :=
  onePass (scaleVec (t.q * base c^2) (atomCode c.t.l c.t.l 0) ++
    scaleVec (2 * base c) (cross c t))
def baseDen : ℕ := (110*10^45)^2 * 2^16
def paidTail (r : Record) (t : Tail) (c : ChannelRow) : Arm :=
  (baseDen*r.d,scaleVec 1100 (receipt c t))

theorem sumValue {p : Config} (hp : OnUnitSphere p) (c : ChannelRow) (t : Tail)
    (hc : approved c = true) :
    (1100:ℝ) * Thomson.Radix.value (Four.sample p) (cross c t) =
      2^16 * ∑ k ∈ range c.t.A.n, (Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.W c t k:ℝ)*K p c.t.l (k/c.t.q) (k%c.t.q) := by
  rw [cross,vector_sum,rangeValue,mul_sum,mul_sum]
  refine sum_congr rfl fun k h => ?_
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp hc).2 _ (List.mem_range.mpr (mem_range.mp h)))
  have H := atom_value hp c.t.l (k/c.t.q) (k%c.t.q) h₂ h₁
  rw [scaleRead]
  unfold K
  linear_combination (Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.W c t k:ℝ) * H

theorem pay_eq {p : Config} (hp : OnUnitSphere p) (r : Record) (t : Tail)
    (c : ChannelRow) (hc : approved c = true) :
    Thomson.Radix.Collection.price (Four.sample p) (paidTail r t c) =
    ExactSoc.aux r t (Star.fromRow p c).2 := by
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  have hdiag := atom_value hp c.t.l c.t.l 0 (by omega) h₁
  change (1100:ℝ) * _ = _ * K p c.t.l c.t.l 0 at hdiag
  have htail := sumValue hp c t hc
  rw [Thomson.Radix.Collection.price,paidTail]
  simp only [Nat.cast_mul,scaleRead,receipt,one_val,eval_app,div_mul_eq_div_div]
  rw [ExactSoc.aux, testBase p c h₀,summed p c h₀]
  push_cast
  congr 1
  rw [div_eq_iff (by norm_num [baseDen] : (baseDen:ℝ) ≠ 0)]
  have main : (1100:ℝ)*(((t.q:ℝ)*(base c:ℝ)^2)*Thomson.Radix.value (Four.sample p)
          (atomCode c.t.l c.t.l 0) + 2*(base c:ℝ)*Thomson.Radix.value (Four.sample p) (cross c t)) =
      2^16 * ((t.q:ℝ)*(base c:ℝ)^2*K p c.t.l c.t.l 0 + 2*(base c:ℝ)*
        (∑ k ∈ range c.t.A.n, (Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.W c t k:ℝ)*K p c.t.l (k/c.t.q) (k%c.t.q))) := by
    linear_combination ((t.q:ℝ)*(base c:ℝ)^2) * hdiag + 2*(base c:ℝ) * htail
  rw [main]
  norm_num [Star.unitScale, baseDen]
  <;> ring

def pack (r : Record) :=
  List.zipWith (paidTail r) r.ch Star.original

theorem quoteEq {p : Config} (hp : OnUnitSphere p) (r : Record) :
    Collection.total (Four.sample p) (pack r) =
    Star.quotes r r.ch (Star.original.map (Star.fromRow p)) := by
  have go (ts : List Tail) (cs : List ChannelRow) (hc : cs.all approved = true) :
      Collection.total (Four.sample p) (List.zipWith (paidTail r) ts cs) =
      Star.quotes r ts (cs.map (Star.fromRow p)) := by
    unfold Star.quotes
    induction ts generalizing cs with
    | nil => rfl
    | cons t ts ih =>
      cases cs with
      | nil => rfl
      | cons c cs =>
        simp only [List.all_cons,Bool.and_eq_true] at hc
        rw [List.zipWith_cons_cons,Collection.total,List.map_cons,List.zipWith_cons_cons,List.sum_cons,
          pay_eq hp r t c hc.1, ih cs hc.2]
  exact go _ _ allApproved
end Project
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Project.quoteEq
