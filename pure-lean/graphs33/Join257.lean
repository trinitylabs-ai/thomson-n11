import Mesh257eLLXbP2
import Mesh257eRXbP3
import MeshReuse
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000

private def flip257 : Reuse.Pose :=
  (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 7 8))

private theorem flips : Reuse.check Deg.G257eRXb.mesh flip257 = true := by
  decide +kernel

/-- Two distinct price tables suffice. Either rim dot is at least
    -7/400, or both are at most that threshold. Equality is retained. -/
theorem energy257 (p : Configuration 11) (hc : Registered.Cell 257 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G257eRXb.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((-7:ℤ):ℝ)/(400:ℤ)
  rcases le_total (dot (x 1) (x 2)) a with hl|hr
  · rcases le_total (dot (x 1) (x 3)) a with hll|hlr
    · exact Deg.G257eLLXb.strong x hp hl hll
    · refine Reuse.reuse flips hp fun hx => Deg.G257eRXb.strong (x ∘ flip257) hx ?_
      have e1 : flip257 1 = 1 := by decide +kernel
      have e2 : flip257 2 = 3 := by decide +kernel
      simp only [Function.comp_apply,e1,e2]
      exact hlr
  · exact Deg.G257eRXb.strong x hp hr
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.energy257
