import DenStandardLut
import GraphStarOutlayCache
import GraphStarOutlayStreams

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
open Thomson.Label725 G725Local

namespace MetricBook
open Direct

theorem stars_ok : Precalc.stars = Direct.fastPoleV := Precalc.allStars.trans fastPoleVE.symm
theorem faces_ok : Precalc.faces = Direct.fastFaceV := Precalc.allFaces.trans fastFaceVE.symm
theorem harmonics_ok : Precalc.harmonics = Direct.fastJointV := Precalc.allHarmonics.trans fastJointVE.symm

def localCached (d : Packet) (r : Array725.Line) (b : PanelGrid) (num : ℕ) : Atom → Arm
  | .loc i j inv tight => locTerm d (localSlot d.domain r.ps (9 * (11 * i + j))) b num inv tight
  | .hankel i j inv => contract b (vectorH (ix i) (ix j) inv) num blockUnit
  | .face f k => contract b (Precalc.faces d f k) num (blockUnit * scaleN.toNat ^ 2)
  | .star a k => contract b (Precalc.stars a k) num (blockUnit * (if k = 2 then 2 else 1))
  | .harmonic l => contract b (Precalc.harmonics l) num (blockUnit * 8)

theorem localCachedE : @localCached = @Direct.fastLocalTerm := by
  funext d r b m a
  cases a <;> simp only [localCached, Direct.fastLocalTerm, stars_ok, faces_ok, harmonics_ok]

def listCached (d : Packet) (r : Array725.Line) (e : Entry) : List Arm :=
  let tape := PriceCodec725.tape e.idx
  (List.finRange e.codes.length).map fun j =>
    localCached d r (readLocal e.fmt e.codes[j]) (Capsule725.get tape j.val) (atomAt e j.val)

theorem listCachedE : @listCached = @Direct.fastLocalList := by
  unfold listCached Direct.fastLocalList
  rw [localCachedE]

def prefixCached {i : ℕ} (t : Tables i) (r : Array725.Line) (D : ℕ)
    (changes : List Conversion) (extra : List Arm) : Plan :=
  let d := source r.k
  fastPayPlan i d (localScale d r) D changes (listCached d r t.e ++ extra)

theorem prefixCachedE : @prefixCached = @Direct.fastPrefixPlan := by
  funext i
  unfold prefixCached Direct.fastPrefixPlan
  rw [listCachedE]

theorem full : @prefixCached = @prefixPlan := prefixCachedE.trans fastPrefixPlanE
end MetricBook

namespace PayRadix
open Spread

theorem quickVec {d : Packet} {s : Scale} {a : Arm} (h : available d s a.2 = true)
    (hs : debit s a.2 ≤ 0) : Balance.settled d s [a] := by
  intro p n hp hn hd
  have hv := (debit_bound hp hn hd s a.2 h).trans
    (show (debit s a.2 : ℝ) ≤ 0 by exact_mod_cast hs)
  have ht := nonpos_of_mul_nonpos_left hv (Nat.cast_pos.mpr s.positive)
  rw [Collection.total, Collection.total, add_zero, Collection.price]
  exact div_nonpos_of_nonpos_of_nonneg ht (by positivity)

end PayRadix
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined

#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.MetricBook.full
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.PayRadix.quickVec
