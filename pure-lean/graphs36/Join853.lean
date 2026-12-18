import Mesh853pLLLFbP0
import Mesh853pLLRFbP0
import Mesh853pRRLFbP0
import Mesh853pRRRFbP1
import Mesh853pLRLRFbP1
import Mesh853pLRRRFbP1
import Mesh853lLR_LFbP1
import Join854
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 5800000
set_option maxRecDepth 26000

private def p853 : Reuse.Pose := (Equiv.swap 1 2).trans ((Equiv.swap 5 6).trans (Equiv.swap 7 8))
private theorem flip853 : Reuse.check Deg.G853pLLLFb.mesh p853 = true := by decide +kernel

theorem energy853 (p : Configuration 11) (hc : Registered.Cell 853 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G853pLLLFb.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((61:ℤ):ℝ)/(500:ℤ)
  let b : ℝ := ((7:ℤ):ℝ)/(100:ℤ)
  let c : ℝ := ((1:ℤ):ℝ)/(20:ℤ)
  let d : ℝ := ((11:ℤ):ℝ)/(100:ℤ)
  have mixed (q : Configuration 11) (hq : physical q Deg.G853pLLLFb.mesh)
      (hx : dot (q 5) (q 10) ≤ b) (hy : a ≤ dot (q 6) (q 10)) :
      comparisonU < energy q := by
    rcases le_total (dot (q 1) (q 7)) d with hl|hr
    · exact Deg.G853lLR_LFb.strong q hq hx hy hl
    rcases le_total (dot (q 7) (q 8)) c with hz|hz
    · exact Deg.G853pLRLRFb.strong q hq hx hy hz hr
    · exact Deg.G853pLRRRFb.strong q hq hx hy hz hr
  refine byTwo (x:=dot (x 5) (x 10)) (y:=dot (x 6) (x 10)) (a:=a) (b:=b)
      ?_ (mixed x hp) ?_ ?_
  · intro i j
    exact (le_total (dot (x 7) (x 8)) c).elim
      (Deg.G853pLLLFb.strong x hp i j) (Deg.G853pLLRFb.strong x hp i j)
  · intro i j
    exact Reuse.reuse flip853 hp fun h => mixed (x ∘ p853) h j i
  · intro i j
    exact (le_total (dot (x 7) (x 8)) c).elim
      (Deg.G853pRRLFb.strong x hp i j) (Deg.G853pRRRFb.strong x hp i j)
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.energy853
