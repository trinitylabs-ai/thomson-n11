import census_bridge.triangulation.TrackA.CatalogComplete
import census_bridge.triangulation.TrackB.HullTriangulates

/-!
# Final Integration: Discharging `triangulate` and `catalog` in `RegisteredCell`

Plugs:
- **Track A** (`SphereTriang.catalog_complete`): every combinatorial 11-vertex 2-sphere
  triangulation matches one of the 1,249 catalog maps `CatalogDegreeTable.faces t`
  via a single vertex permutation `σ : Equiv.Perm (Fin 11)`.
- **Track B** (`SphereTriang.TrackB.hull_triangulates_competitive`): every competitive
  11-point unit-sphere configuration admits a deterministic convex-hull triangulation
  `fs` satisfying both `Triangulates p fs` and `BoundaryMesh p fs`.

directly into `Registered.geom` and `Registered.global_from_mesh_and_prices`, eliminating
both `triangulate` and `catalog` as external premises.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable Registered

/-- `Registered.geom` with both `triangulate` (Track B) and `catalog` (Track A)
completely discharged by Lean 4 kernel proofs. -/
theorem registered_geom_verified {Inside Cap : Configuration 11 → Prop}
    (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (degree : ∀ p fs, Competitive p → Cap p → ¬ Inside p → Triangulates p fs → BoundaryMesh p fs →
      ∀ i, (neighbors fs i).card ≤ 6) :
    ∀ p, OnUnitSphere p → NoCollisions p → Stationary p → energy p ≤ comparisonU →
      Cap p → ¬ Inside p → ∃ g ∈ degreeSixIds.toFinset, Cell g p :=
  Registered.geom Triangulates caps ceilings
    (fun p hc _ _ => TrackB.hull_triangulates_competitive caps ceilings p hc)
    degree
    (fun p fs _ _ _ htri _ => catalog_complete p fs htri)

/-- `Registered.global_from_mesh_and_prices` with both `triangulate` (Track B) and
`catalog` (Track A) completely discharged by Lean 4 kernel proofs. -/
theorem registered_global_verified (root : Configuration 11)
    {Inside Cap : Configuration 11 → Prop}
    (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (degree : ∀ p fs, Competitive p → Cap p → ¬ Inside p → Triangulates p fs → BoundaryMesh p fs →
      ∀ i, (neighbors fs i).card ≤ 6)
    (hr : OnUnitSphere root) (hn : NoCollisions root) (hu : energy root ≤ comparisonU)
    (cap : ∀ p, Competitive p → Cap p)
    (inner : ∀ p, Competitive p → Cap p → Inside p → energy root ≤ energy p)
    (active : ∀ g ∈ activeIds.toFinset, ∀ p, Competitive p → Cap p → ¬ Inside p → Cell g p → False)
    (earlier : ∀ g ∈ earlierIds.toFinset, ∀ p, Competitive p → Cap p → ¬ Inside p → Cell g p → False) :
    IsGlobalMinimum root :=
  Registered.global_from_mesh_and_prices root Triangulates caps ceilings
    (fun p hc _ _ => TrackB.hull_triangulates_competitive caps ceilings p hc)
    degree
    (fun p fs _ _ _ htri _ => catalog_complete p fs htri)
    hr hn hu cap inner active earlier

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.registered_geom_verified
#print axioms Thomson.DelaunayHandoff.SphereTriang.registered_global_verified
