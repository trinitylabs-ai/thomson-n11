import Mesh727kLLLFbP0
import Mesh727nLRLFbP2
import Mesh727nRRLFbP1
import Mesh727lLLRFbP0
import Mesh727lLRRFbP0
import Mesh727lRRRFbP0
import Join854
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 5600000
set_option maxRecDepth 26000

private def p727 : Reuse.Pose := (Equiv.swap 0 10).trans ((Equiv.swap 1 9).trans
  ((Equiv.swap 2 8).trans ((Equiv.swap 3 5).trans (Equiv.swap 4 7))))
private theorem flip727 : Reuse.check Deg.G727kLLLFb.mesh p727 = true := by decide +kernel

theorem energy727 (p : Configuration 11) (hc : Registered.Cell 727 p) :
    comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G727kLLLFb.link t ht] at hp
  rw [← energy_reindex p σ]
  let x := p ∘ σ
  let a : ℝ := ((59:ℤ):ℝ)/(1000:ℤ)
  let b : ℝ := ((1:ℤ):ℝ)/(10:ℤ)
  let c : ℝ := ((29:ℤ):ℝ)/(1000:ℤ)
  let d : ℝ := ((9:ℤ):ℝ)/(200:ℤ)
  let e : ℝ := ((61:ℤ):ℝ)/(500:ℤ)
  have revL {x y : Fin 3 → ℝ} {t : ℝ} (h : dot x y ≤ t) :
      dot y x ≤ t := by rw [Thomson.dot_comm]; exact h
  have revR {x y : Fin 3 → ℝ} {t : ℝ} (h : t ≤ dot x y) :
      t ≤ dot y x := by rw [Thomson.dot_comm]; exact h
  rcases le_total (dot (x 3) (x 5)) c with hl|hr
  · refine byTwo (x:=dot (x 2) (x 5)) (y:=dot (x 3) (x 8)) (a:=a) (b:=b)
      (fun i j => Deg.G727kLLLFb.strong x hp i j hl)
      (fun i j => Deg.G727nLRLFb.strong x hp i j hl) ?_
      (fun i j => Deg.G727nRRLFb.strong x hp i j hl)
    intro i j
    exact Reuse.reuse flip727 hp fun h => Deg.G727nLRLFb.strong
      (x ∘ p727) h (revL j) (revR i) (revL hl)
  · refine byTwo (x:=dot (x 2) (x 5)) (y:=dot (x 3) (x 8)) (a:=d) (b:=e)
      (fun i j => Deg.G727lLLRFb.strong x hp i j hr)
      (fun i j => Deg.G727lLRRFb.strong x hp i j hr) ?_
      (fun i j => Deg.G727lRRRFb.strong x hp i j hr)
    intro i j
    exact Reuse.reuse flip727 hp fun h => Deg.G727lLRRFb.strong
      (x ∘ p727) h (revL j) (revR i) (revR hr)
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.energy727
