import census_bridge.triangulation.TrackB.SphericalEuler
import census_bridge.RegisteredCell

/-!
# Track B Finale: Convex-Hull Triangulation of 11 Unit-Sphere Sites

Assembles the Track B modules (`ExtremeVertices`, `FacetFan`, `EdgeIncidence`,
`VertexLinkCycle`, `AngleSum2D`, `SchlegelCore`, `SchlegelInterior`,
`SchlegelBoundary`, `SphericalEuler`) into the two culminating theorems:

1. `hull_triangulates_of_ball`: any 11 distinct unit-sphere points whose convex hull
   contains a positive-radius closed ball around the origin admit a face list `fs`
   satisfying both `Triangulates p fs` and `BoundaryMesh p fs`.
2. `hull_triangulates_competitive`: corollary for any `Competitive p` configuration,
   plugging directly into `Registered.geom` / `GlobalAssembly.ExteriorInputs.triangulate`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open ThreePhysicalGraphs BoundaryRegistration

/-- Track B main theorem: if 11 distinct sites on `S²` have a positive-radius ball in their
convex hull, then `hullFaces p` is a valid `SimplicialSphere 11` triangulation AND a
`BoundaryMesh p`. -/
theorem hull_triangulates_of_ball (p : Configuration 11) (hs : OnUnitSphere p) (hn : NoCollisions p)
    {c : ℝ} (hc : 0 < c) (hball : Metric.closedBall (0 : E3) c ⊆ hull p) :
    ∃ fs : List ThreePhysicalGraphs.Face, Triangulates p fs ∧ BoundaryMesh p fs := by
  refine ⟨hullFaces p, ⟨hullFaces_nodup hs hn hc hball, ?_⟩, hullFaces_boundaryMesh hs hn hc hball⟩
  exact
    { all_triangles := hullFaces_all_triangles
      edge_two_faces := hullFaces_edge_two_faces hs hn hc hball
      link_single_cycle := hullFaces_link_single_cycle hs hn hc hball
      connected := hullFaces_connected hs hn hc hball
      euler := hullFaces_euler hs hn hc hball }

/-- Track B corollary for competitive 11-point configurations, ready to plug into
`Registered.geom` (`triangulate` hypothesis). -/
theorem hull_triangulates_competitive
    (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (p : Configuration 11) (hc : Competitive p) :
    ∃ fs : List ThreePhysicalGraphs.Face, Triangulates p fs ∧ BoundaryMesh p fs := by
  obtain ⟨hs, hn, st, he⟩ := hc
  obtain ⟨r, rad, hr⟩ := CoveringRadius.finite_radius_for_competitor caps ceilings p hs hn st he
  have hcos : 0 < Real.cos (r * Real.pi / 180) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos, mul_nonneg rad.1 Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr hr.le) Real.pi_pos.le]
  exact hull_triangulates_of_ball p hs hn hcos (ActualSites.physical_hull_contains rad)

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hull_triangulates_of_ball
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.hull_triangulates_competitive
