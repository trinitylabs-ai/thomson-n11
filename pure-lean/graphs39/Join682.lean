import Mesh682ter_LLLFbP1
import Mesh682uLLLRFbP0
import Mesh682edgeLLR_FbP1
import Mesh682uLRLLFbP0
import Mesh682opt0LRLRLFbP2
import Mesh682opt0LRLRRFbP1
import Mesh682edge_RRLFbP1
import Mesh682uLRRRFbP1
import Mesh682uRLLRFbP0
import Mesh682add1RLRLLFbP1
import Mesh682add1RLRLRFbP0
import Mesh682uRLRRFbP1
import Mesh682uRRLLFbP1
import Mesh682add1RRLRLFbP1
import Mesh682add1RRLRRFbP0
import Mesh682uRRRRFbP0
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 11000000
set_option maxRecDepth 29000

theorem energy682 (p : Configuration 11) (hc : Registered.Cell 682 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G682ter_LLLFb.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  rcases le_total (dot (x 4) (x 6)) (((73:ℤ):ℝ)/(1000:ℤ)) with h4_6 | h4_6
  · rcases le_total (dot (x 5) (x 6)) (((73:ℤ):ℝ)/(1000:ℤ)) with h5_6 | h5_6
    · rcases le_total (dot (x 2) (x 5)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_5 | h2_5
      · exact Deg.G682ter_LLLFb.strong x hp h4_6 h5_6 h2_5
      · rcases le_total (dot (x 2) (x 4)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_4 | h2_4
        · exact Deg.G682uLLLRFb.strong x hp h2_4 h4_6 h5_6 h2_5
        · exact Deg.G682uRLLRFb.strong x hp h2_4 h4_6 h5_6 h2_5
    · rcases le_total (dot (x 2) (x 4)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_4 | h2_4
      · exact Deg.G682edgeLLR_Fb.strong x hp h2_4 h4_6 h5_6
      · rcases le_total (dot (x 2) (x 5)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_5 | h2_5
        · rcases le_total (dot (x 3) (x 5)) (((9:ℤ):ℝ)/(200:ℤ)) with h3_5 | h3_5
          · exact Deg.G682add1RLRLLFb.strong x hp h2_4 h4_6 h5_6 h2_5 h3_5
          · exact Deg.G682add1RLRLRFb.strong x hp h2_4 h4_6 h5_6 h2_5 h3_5
        · exact Deg.G682uRLRRFb.strong x hp h2_4 h4_6 h5_6 h2_5
  · rcases le_total (dot (x 2) (x 5)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_5 | h2_5
    · rcases le_total (dot (x 5) (x 6)) (((73:ℤ):ℝ)/(1000:ℤ)) with h5_6 | h5_6
      · rcases le_total (dot (x 2) (x 4)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_4 | h2_4
        · exact Deg.G682uLRLLFb.strong x hp h2_4 h4_6 h5_6 h2_5
        · exact Deg.G682uRRLLFb.strong x hp h2_4 h4_6 h5_6 h2_5
      · exact Deg.G682edge_RRLFb.strong x hp h4_6 h5_6 h2_5
    · rcases le_total (dot (x 2) (x 4)) (((73:ℤ):ℝ)/(1000:ℤ)) with h2_4 | h2_4
      · rcases le_total (dot (x 5) (x 6)) (((73:ℤ):ℝ)/(1000:ℤ)) with h5_6 | h5_6
        · rcases le_total (dot (x 3) (x 4)) (((-31:ℤ):ℝ)/(500:ℤ)) with h3_4 | h3_4
          · exact Deg.G682opt0LRLRLFb.strong x hp h2_4 h4_6 h5_6 h2_5 h3_4
          · exact Deg.G682opt0LRLRRFb.strong x hp h2_4 h4_6 h5_6 h2_5 h3_4
        · exact Deg.G682uLRRRFb.strong x hp h2_4 h4_6 h5_6 h2_5
      · rcases le_total (dot (x 5) (x 6)) (((73:ℤ):ℝ)/(1000:ℤ)) with h5_6 | h5_6
        · rcases le_total (dot (x 3) (x 5)) (((9:ℤ):ℝ)/(200:ℤ)) with h3_5 | h3_5
          · exact Deg.G682add1RRLRLFb.strong x hp h2_4 h4_6 h5_6 h2_5 h3_5
          · exact Deg.G682add1RRLRRFb.strong x hp h2_4 h4_6 h5_6 h2_5 h3_5
        · exact Deg.G682uRRRRFb.strong x hp h2_4 h4_6 h5_6 h2_5
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.energy682
