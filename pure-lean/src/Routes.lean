import Rims
namespace Thomson.Price13.Mid
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxRecDepth 18000
set_option maxHeartbeats 0
def byWheel (k : ℕ) := k ∈ [78,83,85,96]
instance (k : ℕ) : Decidable (byWheel k) := by unfold byWheel;infer_instance

def pathOK (fs : List Face) (e : Side) : Prop :=
  if byWheel e.kind then wheels fs (node e.u) (node e.v)
  else (rates.others.getD e.kind default).high = -3668187 ∧
    ∀ m, m ∈ neighbors fs (node e.u) → m ∉ neighbors fs (node e.v)
instance (fs : List Face) (e : Side) : Decidable (pathOK fs e) := by
  unfold pathOK; infer_instance
theorem routes (g : ℕ) (hg : g ∈ chosen) :
    mesh ((chart g).faces.map asFace) ∧
      ∀ e ∈ extra (chart g), pathOK ((chart g).faces.map asFace) e := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem routingCount :
    (chosen.map (fun g => ((extra (chart g)).filter fun e => decide (byWheel e.kind)).length)).sum = 12
    ∧ (chosen.map (fun g => (chart g).faces.length)).sum = 234
    ∧ ((chosen.flatMap (fun g => (chart g).faces.map Triangle.kind)).toFinset).card = 46 := by
  decide +kernel

theorem extensions (k : ℕ) (h : byWheel k) :
    let r := rates.others.getD k default
    Poly.test (Poly.clear (Poly.surplus r)) r.high (-2132737) .leaf = true := by
  simp only [byWheel,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
end Thomson.Price13.Mid
#print axioms Thomson.Price13.Mid.routes
#print axioms Thomson.Price13.Mid.routingCount
#print axioms Thomson.Price13.Mid.extensions
