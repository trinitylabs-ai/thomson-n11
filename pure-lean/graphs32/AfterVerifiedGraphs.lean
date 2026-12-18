import Global731Pure

/- The checked cells have a strict energy bound under registration alone.
   The exclusions for all other cells retain their original hypotheses. -/
namespace Thomson.R731
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable N11ArchiveKernel

def RowsFor (ids : Finset ℕ) : Prop :=
  ∀ g ∈ ids, ∀ p, Competitive p → Registered.Cell g p → SiteCuts p → False

theorem usePlain (ids doneIds : Finset ℕ)
    (closed : ∀ g ∈ doneIds, ∀ p, Registered.Cell g p → comparisonU < energy p)
    (rest : Plain (ids \ doneIds)) : Plain ids := by
  intro g hg p hp hc
  by_cases h : g ∈ doneIds
  · exact (closed g h p hc).not_ge hp.2.2.2
  · exact rest g (Finset.mem_sdiff.mpr ⟨hg, h⟩) p hp hc

open ThomsonN11ChartData ThomsonN11Stationarity in
theorem afterVerified (doneIds : Finset ℕ)
    (closed : ∀ g ∈ doneIds, ∀ p, Registered.Cell g p → comparisonU < energy p)
    (unported : Plain (nine \ doneIds)) (large : Plain (plainLarge \ doneIds))
    (priced : RowsFor (withRow \ doneIds)) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) := by
  apply global731Pure (usePlain nine doneIds closed unported)
    (usePlain plainLarge doneIds closed large)
  intro g hg p hp hc cuts
  by_cases h : g ∈ doneIds
  · exact (closed g h p hc).not_ge hp.2.2.2
  · exact priced g (Finset.mem_sdiff.mpr ⟨hg, h⟩) p hp hc cuts

end Thomson.R731
#print axioms Thomson.R731.afterVerified
