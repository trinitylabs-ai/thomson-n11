import Mesh172LLaP0
import Mesh172RRaP0
import Mirror172RLa
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors
set_option maxHeartbeats 3800000
/-- Only the first two archive cuts are needed. Outward rounding aligns both
    intervals with the graph involution. The two cut values remain distinct. -/
theorem energy172 (p : Configuration 11) (hc : Registered.Cell 172 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G172LLa.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((366259168317705:ℤ):ℝ)/(2251799813685248:ℤ)
  let b : ℝ := ((2930073346541637:ℤ):ℝ)/(18014398509481984:ℤ)
  have h : b ≤ a := by norm_num [a,b]
  rcases le_total (dot (x 7) (x 8)) a with hl|hr
  · rcases le_total (dot (x 2) (x 4)) b with hll|hlr
    · exact Deg.G172LLa.strong x hp hl (hll.trans h)
    · exact Deg.G172LRa.strong x hp hl hlr
  · rcases le_total (dot (x 2) (x 4)) b with hrl|hrr
    · exact Deg.G172RLa.strong x hp (hrl.trans h) (h.trans hr)
    · exact Deg.G172RRa.strong x hp (h.trans hr) hrr
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.energy172
