import Mesh854dLLLZbP0
import Mesh854dLRLZbP1
import Mesh854dRRLZbP0
import Mesh854dLLRZbP0
import Mesh854dLRRZbP1
import Mesh854dRRRZbP0
import MeshReuse
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000

/-- A cover of two scalar coordinates with a diagonal symmetry.
Overlap and the equality at each cut are included. -/
theorem byTwo {x y a b : ℝ} {P : Prop}
    (ll : x ≤ a → y ≤ a → P)
    (lr : x ≤ b → a ≤ y → P)
    (rl : a ≤ x → y ≤ b → P)
    (rr : b ≤ x → b ≤ y → P) : P := by
  rcases le_total x a with hx|hx
  · rcases le_total y a with hy|hy
    · exact ll hx hy
    · rcases le_total x b with h|h
      · exact lr h hy
      · exact rr h (h.trans (hx.trans hy))
  · rcases le_total y b with hy|hy
    · exact rl hx hy
    · rcases le_total x b with h|h
      · exact lr h (hx.trans (h.trans hy))
      · exact rr h hy

private def p854 : Reuse.Pose := (Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans (Equiv.swap 8 9))
private theorem flip854 : Reuse.check Deg.G854dLLLZb.mesh p854 = true := by decide +kernel

theorem energy854 (p : Configuration 11) (hc : Registered.Cell 854 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G854dLLLZb.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((133:ℤ):ℝ)/(1000:ℤ)
  let b : ℝ := ((1:ℤ):ℝ)/(125:ℤ)
  let c : ℝ := ((151:ℤ):ℝ)/(1000:ℤ)
  rcases le_total (dot (x 1) (x 7)) c with hl|hr
  · refine byTwo (x:=dot (x 7) (x 8)) (y:=dot (x 7) (x 9)) (a:=a) (b:=a)
      (fun i j => Deg.G854dLLLZb.strong x hp i j hl)
      (fun i j => Deg.G854dLRLZb.strong x hp i j hl) ?_
      (fun i j => Deg.G854dRRLZb.strong x hp i j hl)
    intro i j
    exact Reuse.reuse flip854 hp fun h => Deg.G854dLRLZb.strong (x ∘ p854) h j i hl
  · refine byTwo (x:=dot (x 7) (x 8)) (y:=dot (x 7) (x 9)) (a:=b) (b:=b)
      (fun i j => Deg.G854dLLRZb.strong x hp i j hr)
      (fun i j => Deg.G854dLRRZb.strong x hp i j hr) ?_
      (fun i j => Deg.G854dRRRZb.strong x hp i j hr)
    intro i j
    exact Reuse.reuse flip854 hp fun h => Deg.G854dLRRZb.strong (x ∘ p854) h j i hr
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.byTwo
#print axioms Thomson.Graph18.Joined.energy854
