import Mesh963bRRRXbP0
import Mesh963bLLLXbP0
import Mesh963bLRRXbP0
import Mesh963bLLRXbP0
import MeshReuse
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000

/-- Sort three undirected edges only up to the number below b.
The all-low case needs the larger cutoff a because the third edge may be in [b,a]. -/
theorem byThree {x y z a b : ℝ} {P : Prop} (hab : b ≤ a)
    (lll : x ≤ a → y ≤ a → z ≤ a → P)
    (llr : x ≤ b → y ≤ b → a ≤ z → P)
    (lrl : x ≤ b → a ≤ y → z ≤ b → P)
    (rll : a ≤ x → y ≤ b → z ≤ b → P)
    (lrr : x ≤ b → b ≤ y → b ≤ z → P)
    (rlr : b ≤ x → y ≤ b → b ≤ z → P)
    (rrl : b ≤ x → b ≤ y → z ≤ b → P)
    (rrr : b ≤ x → b ≤ y → b ≤ z → P) : P := by
  rcases le_total x b with hx|hx <;> rcases le_total y b with hy|hy <;>
    rcases le_total z b with hz|hz
  · exact lll (hx.trans hab) (hy.trans hab) (hz.trans hab)
  · exact (le_total z a).elim (lll (hx.trans hab) (hy.trans hab)) (llr hx hy)
  · exact (le_total y a).elim (fun h => lll (hx.trans hab) h (hz.trans hab)) (fun h => lrl hx h hz)
  · exact lrr hx hy hz
  · exact (le_total x a).elim (fun h => lll h (hy.trans hab) (hz.trans hab)) (fun h => rll h hy hz)
  · exact rlr hx hy hz
  · exact rrl hx hy hz
  · exact rrr hx hy hz

private def p45 : Reuse.Pose := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 8 9))
private def p46 : Reuse.Pose := (Equiv.swap 1 3).trans ((Equiv.swap 4 6).trans (Equiv.swap 7 9))
private def p56 : Reuse.Pose := (Equiv.swap 1 2).trans ((Equiv.swap 5 6).trans (Equiv.swap 7 8))
private theorem flip45 : Reuse.check Deg.G963bLLLXb.mesh p45 = true := by decide +kernel
private theorem flip46 : Reuse.check Deg.G963bLLLXb.mesh p46 = true := by decide +kernel
private theorem flip56 : Reuse.check Deg.G963bLLLXb.mesh p56 = true := by decide +kernel

theorem energy963 (p : Configuration 11) (hc : Registered.Cell 963 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G963bLLLXb.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((13:ℤ):ℝ)/(100:ℤ)
  let b : ℝ := ((7:ℤ):ℝ)/(100:ℤ)
  refine byThree (x:=dot (x 4) (x 10)) (y:=dot (x 5) (x 10))
    (z:=dot (x 6) (x 10)) (a:=a) (b:=b) (by norm_num [a,b])
    (Deg.G963bLLLXb.strong x hp) (Deg.G963bLLRXb.strong x hp) ?_ ?_
    (Deg.G963bLRRXb.strong x hp) ?_ ?_ (Deg.G963bRRRXb.strong x hp)
  · intro h4 h5 h6
    refine Reuse.reuse flip56 hp fun h => Deg.G963bLLRXb.strong (x ∘ p56) h ?_ ?_ ?_
    · exact h4
    · exact h6
    · exact h5
  · intro h4 h5 h6
    refine Reuse.reuse flip46 hp fun h => Deg.G963bLLRXb.strong (x ∘ p46) h ?_ ?_ ?_
    · exact h6
    · exact h5
    · exact h4
  · intro h4 h5 h6
    refine Reuse.reuse flip45 hp fun h => Deg.G963bLRRXb.strong (x ∘ p45) h ?_ ?_ ?_
    · exact h5
    · exact h4
    · exact h6
  · intro h4 h5 h6
    refine Reuse.reuse flip46 hp fun h => Deg.G963bLRRXb.strong (x ∘ p46) h ?_ ?_ ?_
    · exact h6
    · exact h5
    · exact h4
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.byThree
#print axioms Thomson.Graph18.Joined.energy963
