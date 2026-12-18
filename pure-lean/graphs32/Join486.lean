import Mesh486RpP3
import Mesh486LLpP3
import Mesh486LRpP1

namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors
set_option maxHeartbeats 3800000

/-- Both original closed cut tests, including the two equality seams.
    No old energy receipt is introduced as an assumption. -/
theorem energy486 (p : Configuration 11) (hc : Registered.Cell 486 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G486Rp.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((1540006201584619:ℤ):ℝ)/(9007199254740992:ℤ)
  rcases le_total (dot (x 3) (x 5)) a with hl|hr
  · rcases le_total (dot (x 5) (x 10)) a with hll|hlr
    · exact Deg.G486LLp.strong x hp hl hll
    · exact Deg.G486LRp.strong x hp hl hlr
  · exact Deg.G486Rp.strong x hp hr
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.energy486
