import GraphStarOrient
import GraphStarNatural
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
open Finset Thomson.Solid Thomson.Solid.Jet
open Thomson.Solid.Filter (point coeff moments)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option Elab.async false
open Thomson.PairModel Thomson.DelaunayHandoff ThreePhysicalGraphs
open ExactSoc

def base (c : ChannelRow) : ℤ := c.anchor * (if c.t.l = 0 then 1 else 11)
def atCol (c : ChannelRow) (i : ℕ) := (c.t.A.cols[i]?).getD 0
def W (c : ChannelRow) (t : Tail) (k : ℕ) : ℤ :=
  ((List.range t.n).map (fun i => ExactSoc.val t i * c.t.A.col (atCol c i) k)).sum
def K (p : Config) (l i h : ℕ) :=
  Jet.physical p (couple false l (atom l 0) (atom i h))

theorem testBase (p : Config) (c : ChannelRow) (hc : c.t.odd = false) :
    (fromRow p c).2 0 0 = unitScale * ((base c:ℝ)^2*K p c.t.l c.t.l 0) := by
  rw [fromSingle p c hc,gramPrice,hc,nodeF,bilinear]
  simp only [base,Int.cast_mul,apply_ite (Int.cast : ℤ → ℝ),Int.cast_one,
    Int.cast_ofNat,K,pow_two]

theorem distL (p : Config) (l : ℕ) (a : ℝ) (v : Feature) :
    Jet.physical p (couple false l (fun z i => a * atom l 0 z i) v) =
      a * Jet.physical p (couple false l (atom l 0) v) := by
  simpa using bilinear p l a 1 (atom l 0) v

theorem testCross (p : Config) (c : ChannelRow) (hc : c.t.odd = false) (i : ℕ) :
    (fromRow p c).2 0 (i+1) =
      unitScale*((base c:ℝ)*(∑ k ∈ range c.t.A.n,
        (c.t.A.col (atCol c i) k:ℝ) * K p c.t.l (k/c.t.q) (k%c.t.q))) := by
  rw [fromSingle p c hc,gramPrice,hc,nodeF,nodeF,colF,distL,distribute]
  simp only [base,Int.cast_mul,apply_ite (Int.cast : ℤ → ℝ),Int.cast_one,
    Int.cast_ofNat,K,atCol,Thomson.Radix.Fan.Input.feat]

theorem sumW (c : ChannelRow) (t : Tail) (k : ℕ) :
    (W c t k:ℝ) = ∑ i ∈ range t.n, (ExactSoc.val t i:ℝ) * c.t.A.col (atCol c i) k := by
  unfold W
  have eq (m : ℕ) (f : ℕ → ℤ) :
      ((List.range m).map f).sum = ∑ j ∈ range m, f j := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  rw [eq,Int.cast_sum]
  simp only [Int.cast_mul]

theorem summed (p : Config) (c : ChannelRow) (hc : c.t.odd = false) (t : Tail) :
    (∑ i ∈ range t.n, (ExactSoc.val t i:ℝ)*(fromRow p c).2 0 (i+1)) =
      unitScale*((base c:ℝ)*(∑ k ∈ range c.t.A.n,
        (W c t k:ℝ) * K p c.t.l (k/c.t.q) (k%c.t.q))) := by
  simp only [testCross p c hc,mul_sum,sumW,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

def approved (c : ChannelRow) : Bool :=
  decide (c.t.odd = false ∧ c.t.l ≤ 16) &&
    (List.range c.t.A.n).all fun k => decide (k/c.t.q ≤ 16 ∧ c.t.l + k%c.t.q ≤ 16)

theorem allApproved : original.all approved = true := by decide +kernel
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.allApproved
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.summed
