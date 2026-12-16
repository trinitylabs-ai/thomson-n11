import Next
import RootUnique
import census_bridge.triangulation.Integration
import Deg78.Degree

/- The standalone graph layer does not rebuild the ongoing CapCeil windows.
   Supply their statement explicitly to the existing assembly. -/
namespace Thomson.DelaunayHandoff.Assembly
open ThreePhysicalGraphs BoundaryRegistration FaceRelabel CatalogDegreeTable
open SphereTriang Thomson.Graph18
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel

theorem inputs32 (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (rest : GraphObligations remaining32) : ExteriorInputs Triangulates where
  caps := caps
  ceilings := ceilings
  triangulate := fun p hc _ => TrackB.hull_triangulates_competitive caps ceilings p hc
  degree := Thomson.Degree78.degree_le_six caps ceilings
  catalog := fun p fs _ _ htri _ => catalog_complete p fs htri
  graphs := assemble32 rest

theorem global_if32 (bands : RootCover.ExternalBands)
    (caps : CapChain.PhysicalPrices comparisonU)
    (ceilings : CoveringRadius.PhysicalRows comparisonU) (rest : GraphObligations remaining32) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_from_external bands (inputs32 caps ceilings rest)
end Thomson.DelaunayHandoff.Assembly
#print axioms Thomson.DelaunayHandoff.Assembly.inputs32
#print axioms Thomson.DelaunayHandoff.Assembly.global_if32
