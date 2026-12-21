import GraphStarWindow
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

open Thomson.G725
namespace Plate

def raw (j : ℕ) (c : Digits.Code) (b : ℕ) (i k : ℕ) : Digits.Sum :=
  Digits.line c b (basis j i k)
theorem raw_ok (x : ℕ → ℝ) (j : ℕ) (c : Digits.Code) (b i k : ℕ) :
    Digits.Holds (c.arg x) b (raw j c b i k) (Thomson.Radix.value x (basis j i k)) := by
  exact spelled c x b _

def fits (a d : Digits.Sum) := decide (a.z = d.z ∧ a.w ≤ d.w)
theorem fit {x : ℕ → ℝ} {b : ℕ} {a d : Digits.Sum} {v : ℝ}
    (h : Digits.Holds x b a v) (hk : fits a d = true) :
    Digits.Holds x b d v := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true hk
  obtain ⟨n,hn⟩ := h
  refine ⟨n, ?_⟩
  have ea : Digits.add a ⟨0,d.w-a.w⟩ = d := by
    rw [Digits.add,h1,add_zero,Nat.add_sub_of_le h2]
  simpa only [ea,add_zero] using hn.plus (.empty (d.w-a.w))

def rowFit (j : ℕ) (w : Window) (i : ℕ) :=
  (List.range (i+1)).all fun k => fits (raw j w.loan w.b i k) (w.ys i k)

theorem certify {j : ℕ} {w : Window} (h : (List.range w.count).all (rowFit j w) = true) :
    Sound j w := by
  intro x i k hk hi
  apply fit (raw_ok x j w.loan w.b i k)
  have he : rowFit j w i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact List.all_eq_true.mp he k (List.mem_range.mpr (Nat.lt_succ_of_le hk))

def pick (t : List (List Digits.Sum)) (i k : ℕ) :=
  ((t.getD i []).getD k Digits.none)
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.certify
