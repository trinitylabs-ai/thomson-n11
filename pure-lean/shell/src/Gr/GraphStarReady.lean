import GraphStarCombine
import Capsule725

-- begin GraphStarPack
section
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


-- Decode a page of nonnegative multipliers. Any choice is sound. The same
-- page number must be used in the signed polynomial and its cost bound.
def edgeNo (r : Angular.Row) := rows725.findIdx fun v => decide (v.a = r.a ∧ v.b = r.b)
def unit725 : ℕ := 2^64
def angularNums (b : ℕ) : AngleNumerators :=
  ⟨unit725,by decide,(fun i => Capsule725.get b i.val),
   (fun i => Capsule725.get b (11+i.val)),(fun t => Capsule725.get b (22+edgeNo t))⟩

def pairItems (e : ℕ × ℕ) : List PhysicalCharge :=
   [.pair (site e.1) (site e.2) .lower,.pair (site e.1) (site e.2) .upper,
    .pair (site e.1) (site e.2) .both]
def detItems (i : ℕ) : List PhysicalCharge :=
   [.face i false 0 .unit,.face i true 0 .unit] ++
   (List.range 3).flatMap fun a =>
     [.face i false a .lower,.face i false a .upper,.face i true a .lower,.face i true a .upper]
def itemList : List PhysicalCharge :=
  Thomson.Label725.pairs.flatMap pairItems ++ (List.range 18).flatMap detItems ++ [.cap]

theorem numberOfItems : itemList.length = 418 ∧ rows725.length = 27 := by decide +kernel

def getCharges (b : ℕ) : List (ℕ × PhysicalCharge) :=
   ((List.range 418).zipWith (fun i t => (Capsule725.get b (i+49),t)) itemList).filter
     (fun v => decide (v.1 ≠ 0))

def payPlan (i : ℕ) (d : Packet) (s : Scale) (D : ℕ)
    (xs : List Conversion) (others : List Arm) : Plan :=
  ⟨s,D, angularNums (Capsule725.page i), xs,
    charges d unit725 (getCharges (Capsule725.page i)) ++ others⟩

theorem liftedPlan {i : ℕ} (d : Packet) {s : Scale} (hs : ready (routed s) d.domain = true)
    (hk : keyed d.domain) (D : ℕ) (xs : List Conversion) (others : List Arm) (t : Tables i)
    (h : ∀ p : Config, physical p Face725 → energy p ≤ comparisonU →
      Supports p d.domain → ∀ n, fit p n → ∃ u : Terms t,
      fullTerm d p n u (Thomson.R731.Sq.Cold725.unmarked p) ≤
        Collection.total (applySlot (routed s) p n) others) :
    Costed d t (payPlan i d s D xs others) := by
  intro p hp he hd n hn
  have hx := rooted_slots (ready_sound hp n hs) hk
  obtain ⟨u,hu⟩ := h p hp he hd n hn
  refine ⟨u, hu.trans ?_⟩
  simp only [payPlan,append_prices]
  exact le_add_of_nonneg_left (charges_pos hp he hd hx _ _)

def localSlot (fs : List Fact) (ps : List Laurent725.Pair) (k : ℕ) : Slot :=
  let i := k / 99
  let j := (k / 9) % 11
  let a := (i*(21-i))/2+j-i-1
  match fs[2*a]?,fs[2*a+1]?,ps[a]? with
  | some e, some f, some c => .chord e f c.l c.h (k%9)
  | _,_,_ => .bounded []

def width725 : ℕ := 2^72
def sizeOfSlot : Slot → ℕ
  | .bounded _ => width725
  | .chord _ _ l h e =>
    if e = 0 then (width725^2 + l.toNat - 1) / l.toNat
    else (h.toNat^e + width725^(e-1)-1) / width725^(e-1)

def localScale (d : Packet) (r : Array725.Line) : Scale :=
  let f := localSlot d.domain r.ps
  ⟨width725, by decide, f, fun j => sizeOfSlot (f j)⟩

def checkPage (r : Array725.Line) :=
  let d := source r.k
  ready (routed (localScale d r)) d.domain

theorem firstPage : checkPage (Array725.data[0]'(by decide +kernel)) = true := by decide +kernel

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.liftedPlan
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.firstPage
end
