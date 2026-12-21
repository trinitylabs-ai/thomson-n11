import GraphStarGeometry
import GraphStarConversion
import GraphStarConclusion

-- begin GraphStarCash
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


-- Positive additions to the column total. Use the two actual signed endpoints,
-- not the floating box in the solver, and align the inverse chord slots.
abbrev PhysicalCharge := Thomson.Graph18.Joined.CorridorQ.Physical725.Scalar
def chargeOf (d : Packet) (D : ℕ) (v : ℕ) : PhysicalCharge → Arm
| .pair i j s => (D*scaleN.toNat^2,post (multiples (v:ℤ) (pairWord d i j s)))
| .face k c a s => (D*(2^72*scaleN.toNat^2),post (multiples (v:ℤ) (detPoly d k c a s)))
| .cap => (D*1000000000000,(0,(v:ℤ)*40596450508191) :: inverseVec (-(v:ℤ)*1000000000000))

theorem payOf {p : Config} {n : ℕ → Dir} {s : Scale}
    (hx : rooted p (applySlot (routed s) p n))
    (d : Packet) (D : ℕ) (v : ℕ) (t : PhysicalCharge) :
    Thomson.Radix.Collection.price (applySlot (routed s) p n) (chargeOf d D v t) =
      share D v * Physical725.value d p t := by
  have hpos : (0:ℝ) < scaleN := by norm_num [scaleN]
  have heq : (scaleN.toNat:ℝ) = (scaleN:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ scaleN by decide)
  by_cases hd : D = 0
  · cases t <;> simp [chargeOf,share,Thomson.Radix.Collection.price,hd]
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  cases t with
  | pair i j a =>
    simp only [chargeOf,Thomson.Radix.Collection.price,post_ok,mul_read,pair_read,
      share,Physical725.value,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,heq]
    field_simp
  | face k c a u =>
    simp only [chargeOf,Thomson.Radix.Collection.price,post_ok,mul_read,det_read,
      share,Physical725.value,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,heq]
    field_simp
  | cap =>
    rw [chargeOf,Thomson.Radix.Collection.price,Thomson.Radix.value,eval_inverse hx,applySlot,
      share,Physical725.value]
    push_cast
    field_simp
    <;> ring

def charges (d : Packet) (D : ℕ) (ts : List (ℕ × PhysicalCharge)) :=
  ts.map fun u => chargeOf d D u.1 u.2

theorem charges_pos {p : Config} {n : ℕ → Dir} {s : Scale} {d : Packet}
    (hp : physical p Face725) (he : energy p ≤ comparisonU) (hd : Supports p d.domain)
    (hx : rooted p (applySlot (routed s) p n)) (D : ℕ) (ts : List (ℕ × PhysicalCharge)) :
    0 ≤ Collection.total (applySlot (routed s) p n) (charges d D ts) := by
  induction ts with
  | nil => exact le_rfl
  | cons u us ih =>
    unfold charges at *
    rw [List.map_cons,Collection.total,payOf hx]
    exact add_nonneg (mul_nonneg (share_nonneg _ _) (scalar_ok hp hd he _)) ih

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.payOf
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.charges_pos
end

-- begin GraphStarBind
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

def checkOrient (r : Thomson.Price725.Row) := decide
    (r.role ≠ 0 → r.role ≠ 1 → site r.i < site r.j)

theorem positiveOrient {i : ℕ} (hi : i < 402) :
    (atEntry i).role ≠ 0 → (atEntry i).role ≠ 1 → site (atEntry i).i < site (atEntry i).j := by
  have ok : Thomson.Price725.records.all checkOrient = true := by decide +kernel
  have hit : i < Thomson.Price725.records.length := by rw [Thomson.Price725.counts.1];exact hi
  have he := List.all_eq_true.mp ok _ (List.getElem_mem hit)
  simp only [atEntry,List.getElem?_eq_getElem hit,Option.getD_some]
  exact of_decide_eq_true he

def positions (fs : List Fact) := fs.map (fun a => (a.i,a.j))
theorem allKeys {k : ℕ} (hk : k < 76) : keyed (source k).domain := by
  have equal : (List.range 76).all (fun j => decide
      (positions (source j).domain = positions (source 0).domain)) = true := by decide +kernel
  have base : ∀ i j : Vertex, i < j → (i,j) ∈ positions (source 0).domain := by decide +kernel
  intro i j ij
  have hx : positions (source k).domain = positions (source 0).domain :=
    of_decide_eq_true (List.all_eq_true.mp equal k (List.mem_range.mpr hk))
  have hs : (i,j) ∈ positions (source k).domain := hx.symm ▸ base i j ij
  simpa only [positions,List.mem_map,Prod.mk.injEq] using hs

structure Plan where
  frame : Scale
  den : ℕ
  numbers : AngleNumerators
  change : List Conversion
  columns : List Arm

def Plan.write (a : Plan) (g : SheetWave76725.CheckedGroup) (i : ℕ) : Assembly :=
  ⟨routed a.frame, a.den, a.columns, chargeAngles a.numbers g.chart,
   signedAim (atEntry i) :: a.change.map Conversion.arm⟩

def Costed (d : Packet) {i : ℕ} (t : Tables i) (a : Plan) : Prop :=
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU →
    Supports p d.domain → ∀ n, fit p n →
    ∃ u : Terms t, fullTerm d p n u (Thomson.R731.Sq.Cold725.unmarked p) ≤
      Collection.total (applySlot (routed a.frame) p n) a.columns

def Checked (g : SheetWave76725.CheckedGroup) (i : ℕ) (a : Plan) :=
  ∀ (r : Array725.Line), Array725.data[i]? = some r →
  ∀ (w : Coef), table[i]? = some w → accepts (source g.key) w r (a.write g i) = true

theorem plan_sound (g : SheetWave76725.CheckedGroup) (hg : g ∈ SheetWave76725.checked)
    (i : ℕ) (hi : i ∈ (source g.key).rows) (a : Plan) (hc : Checked g i a)
    (paid : ∀ t : Tables i, Costed (source g.key) t a) : Covered g i := by
  intro r hr _ ri w hw t
  have pass := hc r (chordAt hr ri) w hw
  refine ⟨a.write g i,pass,?_⟩
  intro p hp he hs n hn
  have hk := Settlement76.checked_index g hg
  rw [accepts,Bool.and_eq_true] at pass
  have hx := rooted_slots (ready_sound hp n pass.1) (allKeys hk)
  obtain ⟨u,hu⟩ := paid t p hp he hs n hn
  refine ⟨u, (fun j => share a.numbers.den (a.numbers.lower j)),
    (fun j => share a.numbers.den (a.numbers.upper j)),
    (fun j => share a.numbers.den (a.numbers.edge j)),
    (fun _ => share_nonneg _ _), (fun _ => share_nonneg _ _),
    (fun _ _ => share_nonneg _ _),hu,angles_read a.numbers g.chart a.frame p n,?_⟩
  change -((Thomson.Price725.unit:ℝ)*objective (atEntry i) p) ≤ Collection.total (applySlot (routed a.frame) p n)
    (signedAim (atEntry i) :: a.change.map Conversion.arm)
  change rooted p (applySlot (routed a.frame) p n) at hx
  rw [Collection.total,free_transfers hp hx,add_zero,
    aim_read hp hx rfl _ (positiveOrient (validRows _ hk i hi))]

theorem finalize (plans : ∀ g ∈ SheetWave76725.checked, ∀ i ∈ (source g.key).rows,
    ∃ a : Plan, Checked g i a ∧ ∀ t : Tables i, Costed (source g.key) t a)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  refine from_arms ?_ p hn
  intro g hg i hi
  obtain ⟨a,ha,ht⟩ := plans g hg i hi
  exact plan_sound g hg i hi a ha ht

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.positiveOrient
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.allKeys
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.finalize
#check Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.finalize
end
