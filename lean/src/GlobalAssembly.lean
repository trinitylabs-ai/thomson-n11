import RootShellCover
import census_bridge.RegisteredCell

/-!
# One statement: external root bands + exterior inputs → global minimum

Draft by Claude, 2026-12-04.  NOT COMPILED BY ITS AUTHOR.  No `sorry`, no `axiom`, no `native_decide`.

It joins two kernel-checked implications and adds nothing else:
* `RootCover.annulus` (this folder): the root bands cover every distance from the Lean core to 37/50;
* `Registered.geom` (handoff, `census_bridge/RegisteredCell.lean`): a competitive configuration farther than
  37/50 from every root copy lies in one of the 44 registered graph cells, given a triangulation of its hull,
  the degree bound and the catalog match.

Every external result stays a hypothesis: the root bands (`RootCover.ExternalBands`) and the fields of
`ExteriorInputs`.  `Cap` of the generic theorem is taken to be `True`; the pair cap and the covering radius
that the graph receipts need follow from `caps` and `ceilings` for competitive configurations.
-/
namespace Thomson.DelaunayHandoff.Assembly
open ThreePhysicalGraphs BoundaryRegistration FaceRelabel
open CatalogDegreeTable

/-- Everything that is used outside distance 37/50. -/
structure ExteriorInputs (Triangulates : Configuration 11 → List Face → Prop) : Prop where
  /-- external exact pair-cap price table (`cap/CAP_STATIONARY_CHAIN.json`) -/
  caps : CapChain.PhysicalPrices comparisonU
  /-- external exact covering-radius rows (`ceiling/…`) -/
  ceilings : CoveringRadius.PhysicalRows comparisonU
  /-- the hull of a competitive exterior configuration has a triangulation on its 11 sites -/
  triangulate : ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
    ∃ fs, Triangulates p fs ∧ BoundaryMesh p fs
  /-- that triangulation has maximal degree at most six (external degree certificates) -/
  degree : ∀ p fs, Competitive p → ¬ WithinRadius (37 / 50) p → Triangulates p fs → BoundaryMesh p fs →
    ∀ i, (neighbors fs i).card ≤ 6
  /-- it is one of the 1249 catalogued face lists up to one relabeling (external census) -/
  catalog : ∀ p fs, Competitive p → ¬ WithinRadius (37 / 50) p → Triangulates p fs → BoundaryMesh p fs →
    ∃ (t : Fin 1249) (σ : Equiv.Perm (Fin 11)), Nonempty (Matches fs (faces t) σ)
  /-- the 44 graph cells contain no competitive exterior configuration (external exact, one receipt per label) -/
  graphs : ∀ g ∈ degreeSixIds.toFinset, ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
    Registered.Cell g p → False

/-- The graph hypothesis split so that label 724 stands alone. -/
theorem graphs_of_rest_and_724
    (rest : ∀ g ∈ degreeSixIds.toFinset, g ≠ 724 → ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
      Registered.Cell g p → False)
    (g724 : ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p → Registered.Cell 724 p → False) :
    ∀ g ∈ degreeSixIds.toFinset, ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
      Registered.Cell g p → False := by
  intro g hg p hp ho hc
  by_cases e : g = 724
  · subst e
    exact g724 p hp ho hc
  · exact rest g hg e p hp ho hc

/-- No competitive configuration lies outside the core and outside distance 37/50. -/
theorem outside_excluded {Triangulates : Configuration 11 → List Face → Prop}
    (h : ExteriorInputs Triangulates) : OutsideExcluded (WithinRadius (37 / 50)) := by
  intro p hp hout
  have far : ¬ WithinRadius (37 / 50) p := fun w => hout (Or.inr w)
  have hp' := hp
  obtain ⟨hs, hn, st, he⟩ := hp'
  obtain ⟨g, hg, hcell⟩ :=
    Registered.geom (Inside := WithinRadius (37 / 50)) (Cap := fun _ => True) Triangulates h.caps h.ceilings
      (fun q c _ o => h.triangulate q c o)
      (fun q fs c _ o t m => h.degree q fs c o t m)
      (fun q fs c _ o t m => h.catalog q fs c o t m)
      p hs hn st he trivial far
  exact h.graphs g hg p hp far hcell

end Thomson.DelaunayHandoff.Assembly

namespace Thomson.DelaunayHandoff.Assembly
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel
noncomputable section

/-- The whole statement with every external result as a named hypothesis. -/
theorem global_from_external (bands : RootCover.ExternalBands) {Triangulates : _}
    (ext : ExteriorInputs Triangulates) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_of_outside_and_inner_annulus (WithinRadius (37 / 50)) (outside_excluded ext)
    (RootCover.annulus bands)

end
end Thomson.DelaunayHandoff.Assembly

#print axioms Thomson.DelaunayHandoff.Assembly.graphs_of_rest_and_724
#print axioms Thomson.DelaunayHandoff.Assembly.outside_excluded
#print axioms Thomson.DelaunayHandoff.Assembly.global_from_external
