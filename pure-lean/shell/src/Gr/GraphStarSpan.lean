import GraphStarReady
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

-- A span is shared by the prices registered on a packet, including the
-- OBBT and objective rows. Check it once and transport by Line.same.
def spanSlot (fs : List Fact) (ps : List (ℤ × ℤ)) (k : ℕ) : Slot :=
  let i := k / 99
  let j := (k / 9) % 11
  let a := (i*(21-i))/2+j-i-1
  match fs[2*a]?,fs[2*a+1]?,ps[a]? with
  | some e, some f, some c => .chord e f c.1 c.2 (k%9)
  | _,_,_ => .bounded []

theorem spanLocal (d : Packet) (ps : List Laurent725.Pair) :
    spanSlot d.domain (ps.map Array725.spanOf) = localSlot d.domain ps := by
  funext k
  simp only [spanSlot,localSlot,List.getElem?_map]
  generalize k / 99 * (21 - k / 99) / 2 + k / 9 % 11 - k / 99 - 1 = a
  cases d.domain[2*a]? <;> cases d.domain[2*a+1]? <;> cases ps[a]? <;> rfl

def spanScale (k : ℕ) : Scale :=
  let f := spanSlot (source k).domain (Array725.spans[k]?.getD [])
  ⟨width725, by decide, f,fun j => sizeOfSlot (f j)⟩

def spanPass (k : ℕ) := ready (routed (spanScale k)) (source k).domain
def fingerprint : Slot → Option (Vertex × Vertex × ℕ)
  | .bounded _ => none
  | .chord a _ _ _ i => some (a.i,a.j,i)

def keyPower (u : Vertex × Vertex) (i : ℕ) (v : Option (Vertex × Vertex × ℕ)) :=
  decide (v = some (u.1,u.2,i-1))

def based (f : ℕ → Option (Vertex × Vertex × ℕ)) (vs : List (Vertex × Vertex)) :=
  vs.all fun a => decide (a.1 ≠ a.2) && (List.range 10).all fun i =>
    if i = 1 then true else keyPower a i (f (9*(11*a.1.val+a.2.val) + (i-1)))

theorem based_ready (t : Scale) (fs : List Fact) :
    ready t fs = based (fun k => fingerprint (t.coord k)) (positions fs) := by
  have hs (a : Fact) (i : ℕ) (v : Slot) :
      samePower a i v = keyPower (a.i,a.j) i (fingerprint v) := by
    cases v with
    | bounded v => simp [fingerprint,keyPower,samePower]
    | chord b _ _ _ k =>
      simp [samePower,keyPower,fingerprint,eq_comm (a := b.i),eq_comm (a := b.j)]
  simp only [ready,based,positions,List.all_map,Function.comp_def,hs]

def shapeAt (fs : List (Vertex × Vertex)) (len k : ℕ) :=
  let i := k / 99
  let j := (k / 9) % 11
  let a := (i*(21-i))/2+j-i-1
  match fs[2*a]?,fs[2*a+1]?,decide (a < len) with
  | some e, some _, true => some (e.1,e.2,k%9)
  | _,_,_ => none

theorem shapeSlot (fs : List Fact) (ps : List (ℤ × ℤ)) (k : ℕ) :
    fingerprint (spanSlot fs ps k) = shapeAt (positions fs) ps.length k := by
  simp only [spanSlot,shapeAt,positions,List.getElem?_map]
  generalize k / 99 * (21 - k / 99) / 2 + k / 9 % 11 - k / 99 - 1 = a
  by_cases h : a < ps.length
  · rw [List.getElem?_eq_getElem h,decide_eq_true h]
    cases fs[2*a]? <;> cases fs[2*a+1]? <;> rfl
  · rw [List.getElem?_eq_none (le_of_not_gt h),decide_eq_false h]
    cases fs[2*a]? <;> cases fs[2*a+1]? <;> rfl

theorem checkShape (k : ℕ) :
    spanPass k = based (fun j => if j < 2048 then
      shapeAt (positions (source k).domain) ((Array725.spans[k]?).getD []).length j
      else none) (positions (source k).domain) := by
  rw [spanPass,based_ready]
  apply congrArg (fun f => based f (positions (source k).domain))
  funext j
  by_cases h : j < 2048
  · simp only [routed,spanScale,if_pos h,shapeSlot]
  · simp only [routed,if_neg h,fingerprint]

theorem paperSize : (List.range 76).all (fun j => decide
    (positions (source j).domain = positions (source 0).domain ∧
      ((Array725.spans[j]?).getD []).length = 55)) = true := by decide +kernel

theorem allSpans : (List.range 76).all spanPass = true := by
  have example0 : based (fun j => if j < 2048 then shapeAt (positions (source 0).domain) 55 j
    else none) (positions (source 0).domain) = true := by decide +kernel
  refine List.all_eq_true.mpr ?_
  intro k hk
  obtain ⟨hf,he⟩ := of_decide_eq_true (List.all_eq_true.mp paperSize k hk)
  rw [checkShape,hf,he]
  exact example0

theorem everyPrice (r : Array725.Line) (h : r.k < 76) : checkPage r = true := by
  have ok := List.all_eq_true.mp allSpans r.k (List.mem_range.mpr h)
  simp only [spanPass,spanScale,r.same,Option.getD_some,spanLocal] at ok
  exact ok

theorem everyLine : ∀ r ∈ Array725.data, checkPage r = true := by
  intro r hr
  have h : (r.k,r.i) ∈ Array725.data.map Array725.request := List.mem_map.mpr ⟨r,hr,rfl⟩
  rw [ChordPrice.layout,ChordPrice.demand] at h
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  apply everyPrice
  rw [← (Prod.mk.inj eq).1]
  exact List.mem_range.mp hk
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.allSpans
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.everyLine
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.finalize
#print axioms Thomson.R731.Sq.Cold725.unperturbed
#print axioms Thomson.R731.Sq.Cold725.charged
#print axioms Thomson.Radix.Fan.C725Pay.transfer_cost
#check Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.finalize
