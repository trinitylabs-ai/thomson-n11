import GraphStarCast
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

open Thomson.G725 Thomson.Label725
namespace Plate
open ExactSoc Star.Apex
open Star (ChannelRow)
def atomV (c : ChannelRow) (k : ℕ) := Project.atomCode c.t.l (k/c.t.q) (k%c.t.q)
def atomAt (x : ℕ → ℝ) (c : ChannelRow) (k : ℕ) := Thomson.Radix.value x (atomV c k)
def anchors (x : ℕ → ℝ) (c : ChannelRow) :=
  Thomson.Radix.value x (Project.atomCode c.t.l c.t.l 0)
def holder (c : ChannelRow) (i k : ℕ) : ℤ := c.t.A.col (atCol c i) k
def byCol (x : ℕ → ℝ) (c : ChannelRow) (i : ℕ) :=
  Digits.total c.t.A.n fun k => (holder c i k:ℝ)*atomAt x c k
theorem transpose (x : ℕ → ℝ) (c : ChannelRow) (t : Tail) :
    Thomson.Radix.value x (Project.cross c t) =
      Digits.total t.n (fun i => (ExactSoc.val t i:ℝ)*byCol x c i) := by
  rw [Project.cross,vector_sum]
  simp only [scaleRead,Digits.total,byCol,Star.Apex.rangeValue, Star.Apex.sumW,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    exact mul_assoc _ _ _
structure Stencil where
  key : Digits.Sum
  columns : List Digits.Sum
def Stencil.view (d : Stencil) (i : ℕ) := d.columns.getD i Digits.none
def legal (u : Digits.Code) (b : ℕ) (c : ChannelRow) (z : Stencil) : Prop :=
  ∀ x : ℕ → ℝ, Digits.Holds (u.arg x) b z.key (anchors x c) ∧
    ∀ i, i < z.columns.length → Digits.Holds (u.arg x) b (z.view i) (byCol x c i)
def compileCol (c : ChannelRow) (basis : ℕ → Digits.Sum) (i : ℕ) :=
  Digits.linear (holder c i) basis (List.range c.t.A.n)
def stencilTest (u : Digits.Code) (b : ℕ) (c : ChannelRow) (z : Stencil)
    (data : List Digits.Sum) :=
  fits (Digits.line u b (Project.atomCode c.t.l c.t.l 0)) z.key &&
  (List.range c.t.A.n).all (fun k => fits (Digits.line u b (atomV c k)) (data.getD k Digits.none)) &&
  (List.range z.columns.length).all (fun i =>
    fits (compileCol c (fun k => data.getD k Digits.none) i) (z.view i))

theorem stencilOK {u : Digits.Code} {b : ℕ} {c : ChannelRow} {z : Stencil}
    (data : List Digits.Sum) (h : stencilTest u b c z data = true) : legal u b c z := by
  simp only [stencilTest,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  intro x
  refine ⟨fit (spelled _ _ _ _) h.1.1, ?_⟩
  intro i hi
  exact fit (Digits.linear_ok _ _ _ (atomAt x c) fun k hk =>
    fit (spelled _ _ _ _) (h.1.2 k (List.mem_range.mp hk))) (h.2 i hi)

def bookItem (c : ChannelRow) (t : Tail) (z : Stencil) :=
  Digits.add (Digits.prod (t.q*Star.Apex.base c^2) z.key)
    (Digits.prod (2 * Star.Apex.base c)
      (Digits.linear (ExactSoc.val t) z.view (List.range t.n)))

theorem itemOK {u : Digits.Code} {b : ℕ} {c : ChannelRow} {z : Stencil}
    (hz : legal u b c z) (x : ℕ → ℝ) (t : Tail) (h : t.n ≤ z.columns.length) :
    Digits.Holds (u.arg x) b (bookItem c t z) (Thomson.Radix.value x (Project.receipt c t)) := by
  rw [Project.receipt,one_val,eval_app,scaleRead,scaleRead,transpose]
  exact ((hz x).1.mul _).plus ((Digits.linear_ok _ _ _ (byCol x c)
    fun i hi => (hz x).2 i (lt_of_lt_of_le (List.mem_range.mp hi) h)).mul _)
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.stencilOK
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.itemOK
