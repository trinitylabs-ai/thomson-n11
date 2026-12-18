import Mesh1169broadLLLLLLFbP0
import Mesh1169light__RRRRFbP0
import Mesh1169broadLRLRLRFbP0
import Mesh1169broadLRLRRRFbP0
import Mesh1169broadLRRLRRFbP0
import Mesh1169broadLLLRLRFbP0
import Mesh1169broadLLLLLRFbP0
import Mesh1169broadLLLRRRFbP1
import Mesh1169pair0LLLLLRRFbP0
import Mesh1169pair0RLLLLRRFbP0
import Mesh1169pair1LLRLRRLFbP0
import Mesh1169pair1RLRLRRLFbP0
import Mesh1169sml0LLLRRLFbP0
import Mesh1169sml1LLLRRLFbP0
import Mesh1169sml2LLLRRLFbP0
import Mesh1169sml3LLLRRLFbP1
import Mesh1169four0FbP0
import MeshReuse
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 16000000
set_option maxRecDepth 29000
namespace Glued1169
private theorem reverseL {x y : Fin 3 → ℝ} {t : ℝ} (h : dot x y ≤ t) : dot y x ≤ t := by rw [Thomson.dot_comm]; exact h
private theorem reverseR {x y : Fin 3 → ℝ} {t : ℝ} (h : t ≤ dot x y) : t ≤ dot y x := by rw [Thomson.dot_comm]; exact h
private def pose0 : Reuse.Pose := ((Equiv.swap 0 1).trans ((Equiv.swap 4 5).trans ((Equiv.swap 6 7).trans (Equiv.swap 8 9))))
private theorem flip0 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose0 = true := by decide +kernel
private def pose1 : Reuse.Pose := ((Equiv.swap 0 6).trans ((Equiv.swap 1 7).trans (Equiv.swap 3 10)))
private theorem flip1 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose1 = true := by decide +kernel
private def pose2 : Reuse.Pose := ((Equiv.swap 0 7).trans ((Equiv.swap 1 6).trans ((Equiv.swap 3 10).trans ((Equiv.swap 4 5).trans (Equiv.swap 8 9)))))
private theorem flip2 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose2 = true := by decide +kernel
private def pose3 : Reuse.Pose := ((Equiv.swap 2 3).trans ((Equiv.swap 6 8).trans (Equiv.swap 7 9)))
private theorem flip3 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose3 = true := by decide +kernel
private def pose4 : Reuse.Pose := ((Equiv.swap 0 1).trans ((Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans ((Equiv.swap 6 9).trans (Equiv.swap 7 8)))))
private theorem flip4 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose4 = true := by decide +kernel
private def pose5 : Reuse.Pose := ((Equiv.swap 0 8).trans ((Equiv.swap 1 9).trans (Equiv.swap 2 10)))
private theorem flip5 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose5 = true := by decide +kernel
private def pose6 : Reuse.Pose := ((Equiv.swap 0 9).trans ((Equiv.swap 1 8).trans ((Equiv.swap 2 10).trans ((Equiv.swap 4 5).trans (Equiv.swap 6 7)))))
private theorem flip6 : Reuse.check Deg.G1169broadLLLLLLFb.mesh pose6 = true := by decide +kernel
private theorem branch0 (q : Configuration 11) (hp : physical q Deg.G1169broadLLLLLLFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e2 : dot (q 3) (q 4) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e3 : dot (q 3) (q 5) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e4 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 4) (q 10))
    (e5 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 5) (q 10))
    : comparisonU < energy q := by
  rcases le_total (dot (q 0) (q 1)) (((29:ℤ):ℝ)/(100:ℤ)) with s0|s0
  · exact Deg.G1169pair0LLLLLRRFb.strong q hp e0 e1 e2 e3 e4 e5 s0
  exact Deg.G1169pair0RLLLLRRFb.strong q hp e0 e1 e2 e3 e4 e5 s0
private theorem branch1 (q : Configuration 11) (hp : physical q Deg.G1169broadLLLLLLFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e1 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 2) (q 5))
    (e2 : dot (q 3) (q 4) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e3 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 4) (q 10))
    (e5 : dot (q 5) (q 10) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    : comparisonU < energy q := by
  rcases le_total (dot (q 6) (q 10)) (((29:ℤ):ℝ)/(100:ℤ)) with s0|s0
  · exact Deg.G1169pair1LLRLRRLFb.strong q hp e0 e1 e2 e3 e4 e5 s0
  rcases le_total (dot (q 8) (q 10)) (((29:ℤ):ℝ)/(100:ℤ)) with s1|s1
  · exact Reuse.reuse flip3 hp fun h3 => Deg.G1169pair1LLRLRRLFb.strong (q ∘ pose3) h3 e2 e3 e0 e1 e4 e5 s1
  exact Deg.G1169pair1RLRLRRLFb.strong q hp e0 e1 e2 e3 e4 e5 s0 s1
private theorem branch2 (q : Configuration 11) (hp : physical q Deg.G1169broadLLLLLLFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e2 : dot (q 3) (q 4) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    (e3 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : ((23:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 4) (q 10))
    (e5 : dot (q 5) (q 10) ≤ ((23:ℤ):ℝ)/(1000:ℤ))
    : comparisonU < energy q := by
  rcases le_total (dot (q 3) (q 9)) (((29:ℤ):ℝ)/(100:ℤ)) with s0|s0
  · exact Deg.G1169sml0LLLRRLFb.strong q hp e0 e1 e2 e3 e4 e5 s0
  rcases le_total (dot (q 8) (q 10)) (((29:ℤ):ℝ)/(100:ℤ)) with s1|s1
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169sml0LLLRRLFb.strong (q ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseL e2) (reverseL s1)
  rcases le_total (dot (q 0) (q 2)) (((29:ℤ):ℝ)/(100:ℤ)) with s2|s2
  · exact Deg.G1169sml1LLLRRLFb.strong q hp e0 e1 e2 e3 e4 e5 s2
  rcases le_total (dot (q 2) (q 7)) (((29:ℤ):ℝ)/(100:ℤ)) with s3|s3
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169sml1LLLRRLFb.strong (q ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseL e2) (reverseL s3)
  rcases le_total (dot (q 1) (q 3)) (((29:ℤ):ℝ)/(100:ℤ)) with s4|s4
  · exact Deg.G1169sml2LLLRRLFb.strong q hp e0 e1 e2 e3 e4 e5 s4
  rcases le_total (dot (q 6) (q 10)) (((29:ℤ):ℝ)/(100:ℤ)) with s5|s5
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169sml2LLLRRLFb.strong (q ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseL e2) s5
  rcases le_total (dot (q 0) (q 3)) (((29:ℤ):ℝ)/(100:ℤ)) with s6|s6
  · exact Deg.G1169sml3LLLRRLFb.strong q hp e0 e1 e2 e3 e4 e5 s6
  rcases le_total (dot (q 7) (q 10)) (((29:ℤ):ℝ)/(100:ℤ)) with s7|s7
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169sml3LLLRRLFb.strong (q ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseL e2) s7
  exact Deg.G1169four0Fb.strong q hp e0 e1 e2 e3 e4 e5 s0 s1 s2 s3 s6 s7 s4 s5
theorem uniform (x : Configuration 11) (hp : physical x Deg.G1169broadLLLLLLFb.mesh) : comparisonU < energy x := by
  rcases le_total (dot (x 2) (x 4)) (((23:ℤ):ℝ)/(1000:ℤ)) with e0|e0 <;>
  rcases le_total (dot (x 2) (x 5)) (((23:ℤ):ℝ)/(1000:ℤ)) with e1|e1 <;>
  rcases le_total (dot (x 3) (x 4)) (((23:ℤ):ℝ)/(1000:ℤ)) with e2|e2 <;>
  rcases le_total (dot (x 3) (x 5)) (((23:ℤ):ℝ)/(1000:ℤ)) with e3|e3 <;>
  rcases le_total (dot (x 4) (x 10)) (((23:ℤ):ℝ)/(1000:ℤ)) with e4|e4 <;>
  rcases le_total (dot (x 5) (x 10)) (((23:ℤ):ℝ)/(1000:ℤ)) with e5|e5
  · exact Deg.G1169broadLLLLLLFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G1169broadLLLLLRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip0 hp fun h0 => Deg.G1169broadLLLLLRFb.strong (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact branch0 x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip1 hp fun h1 => Deg.G1169broadLLLLLRFb.strong (x ∘ pose1) h1 e0 e1 (reverseL e4) (reverseL e5) (reverseL e2) (reverseR e3)
  · exact Deg.G1169broadLLLRLRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact branch2 x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G1169broadLLLRRRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169broadLLLLLRFb.strong (x ∘ pose2) h2 e1 e0 (reverseL e5) (reverseL e4) (reverseL e3) (reverseR e2)
  · exact Reuse.reuse flip0 hp fun h0 => branch2 (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip0 hp fun h0 => Deg.G1169broadLLLRLRFb.strong (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip0 hp fun h0 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun h1 => branch0 (x ∘ pose1) h1 e0 e1 (reverseL e4) (reverseL e5) (reverseR e2) (reverseR e3)
  · exact Reuse.reuse flip1 hp fun h1 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose1) h1 e0 e1 (reverseL e4) (reverseR e5) (reverseR e2) (reverseR e3)
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseR e2)
  · exact Deg.G1169light__RRRRFb.strong x hp e2 e3 e4 e5
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169broadLLLLLRFb.strong (x ∘ pose5) h5 (reverseL e4) (reverseL e5) e2 e3 (reverseL e0) (reverseR e1)
  · exact Reuse.reuse flip3 hp fun h3 => Deg.G1169broadLLLRLRFb.strong (x ∘ pose3) h3 e2 e3 e0 e1 e4 e5
  · exact Reuse.reuse flip3 hp fun h3 => branch2 (x ∘ pose3) h3 e2 e3 e0 e1 e4 e5
  · exact Reuse.reuse flip3 hp fun h3 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose3) h3 e2 e3 e0 e1 e4 e5
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169broadLLLRLRFb.strong (x ∘ pose5) h5 (reverseL e4) (reverseL e5) e2 e3 (reverseL e0) (reverseR e1)
  · exact Deg.G1169broadLRLRLRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact branch1 x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G1169broadLRLRRRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip6 hp fun h6 => branch2 (x ∘ pose6) h6 (reverseL e5) (reverseL e4) e3 e2 (reverseR e1) (reverseL e0)
  · exact Reuse.reuse flip1 hp fun h1 => branch1 (x ∘ pose1) h1 e0 e1 (reverseL e4) (reverseR e5) (reverseR e2) (reverseL e3)
  · exact Reuse.reuse flip6 hp fun h6 => branch1 (x ∘ pose6) h6 (reverseL e5) (reverseR e4) e3 e2 (reverseR e1) (reverseL e0)
  · exact Deg.G1169broadLRRLRRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip1 hp fun h1 => Reuse.reuse flip3 h1 fun h3 => Deg.G1169broadLLLRRRFb.strong ((x ∘ pose1) ∘ pose3) h3 (reverseL e4) (reverseL e5) e0 e1 (reverseR e2) (reverseR e3)
  · exact Reuse.reuse flip1 hp fun h1 => Deg.G1169broadLRLRRRFb.strong (x ∘ pose1) h1 e0 e1 (reverseL e4) (reverseR e5) (reverseR e2) (reverseR e3)
  · exact Reuse.reuse flip1 hp fun h1 => Deg.G1169broadLRRLRRFb.strong (x ∘ pose1) h1 e0 e1 (reverseR e4) (reverseL e5) (reverseR e2) (reverseR e3)
  · exact Deg.G1169light__RRRRFb.strong x hp e2 e3 e4 e5
  · exact Reuse.reuse flip6 hp fun h6 => Deg.G1169broadLLLLLRFb.strong (x ∘ pose6) h6 (reverseL e5) (reverseL e4) e3 e2 (reverseL e1) (reverseR e0)
  · exact Reuse.reuse flip4 hp fun h4 => branch2 (x ∘ pose4) h4 e3 e2 e1 e0 e5 e4
  · exact Reuse.reuse flip4 hp fun h4 => Deg.G1169broadLLLRLRFb.strong (x ∘ pose4) h4 e3 e2 e1 e0 e5 e4
  · exact Reuse.reuse flip4 hp fun h4 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose4) h4 e3 e2 e1 e0 e5 e4
  · exact Reuse.reuse flip5 hp fun h5 => branch2 (x ∘ pose5) h5 (reverseL e4) (reverseL e5) e2 e3 (reverseR e0) (reverseL e1)
  · exact Reuse.reuse flip5 hp fun h5 => branch1 (x ∘ pose5) h5 (reverseL e4) (reverseR e5) e2 e3 (reverseR e0) (reverseL e1)
  · exact Reuse.reuse flip2 hp fun h2 => branch1 (x ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseL e2)
  · exact Reuse.reuse flip0 hp fun h0 => Deg.G1169broadLRRLRRFb.strong (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip6 hp fun h6 => Deg.G1169broadLLLRLRFb.strong (x ∘ pose6) h6 (reverseL e5) (reverseL e4) e3 e2 (reverseL e1) (reverseR e0)
  · exact Reuse.reuse flip0 hp fun h0 => branch1 (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip0 hp fun h0 => Deg.G1169broadLRLRLRFb.strong (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip0 hp fun h0 => Deg.G1169broadLRLRRRFb.strong (x ∘ pose0) h0 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun h1 => Reuse.reuse flip4 h1 fun h4 => Deg.G1169broadLLLRRRFb.strong ((x ∘ pose1) ∘ pose4) h4 (reverseL e5) (reverseL e4) e1 e0 (reverseR e3) (reverseR e2)
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169broadLRRLRRFb.strong (x ∘ pose2) h2 e1 e0 (reverseR e5) (reverseL e4) (reverseR e3) (reverseR e2)
  · exact Reuse.reuse flip2 hp fun h2 => Deg.G1169broadLRLRRRFb.strong (x ∘ pose2) h2 e1 e0 (reverseL e5) (reverseR e4) (reverseR e3) (reverseR e2)
  · exact Deg.G1169light__RRRRFb.strong x hp e2 e3 e4 e5
  · exact Reuse.reuse flip5 hp fun h5 => branch0 (x ∘ pose5) h5 (reverseL e4) (reverseL e5) e2 e3 (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip1 hp fun h1 => Reuse.reuse flip5 h1 fun h5 => Deg.G1169broadLLLRRRFb.strong ((x ∘ pose1) ∘ pose5) h5 e2 e3 (reverseL e4) (reverseR e5) (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip1 hp fun h1 => Reuse.reuse flip6 h1 fun h6 => Deg.G1169broadLLLRRRFb.strong ((x ∘ pose1) ∘ pose6) h6 e3 e2 (reverseL e5) (reverseR e4) (reverseR e1) (reverseR e0)
  · exact Reuse.reuse flip3 hp fun h3 => Deg.G1169light__RRRRFb.strong (x ∘ pose3) h3 e0 e1 e4 e5
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose5) h5 (reverseL e4) (reverseL e5) e2 e3 (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169broadLRLRRRFb.strong (x ∘ pose5) h5 (reverseL e4) (reverseR e5) e2 e3 (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip6 hp fun h6 => Deg.G1169broadLRRLRRFb.strong (x ∘ pose6) h6 (reverseL e5) (reverseR e4) e3 e2 (reverseR e1) (reverseR e0)
  · exact Reuse.reuse flip3 hp fun h3 => Deg.G1169light__RRRRFb.strong (x ∘ pose3) h3 e0 e1 e4 e5
  · exact Reuse.reuse flip6 hp fun h6 => Deg.G1169broadLLLRRRFb.strong (x ∘ pose6) h6 (reverseL e5) (reverseL e4) e3 e2 (reverseR e1) (reverseR e0)
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169broadLRRLRRFb.strong (x ∘ pose5) h5 (reverseL e4) (reverseR e5) e2 e3 (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip6 hp fun h6 => Deg.G1169broadLRLRRRFb.strong (x ∘ pose6) h6 (reverseL e5) (reverseR e4) e3 e2 (reverseR e1) (reverseR e0)
  · exact Reuse.reuse flip3 hp fun h3 => Deg.G1169light__RRRRFb.strong (x ∘ pose3) h3 e0 e1 e4 e5
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169light__RRRRFb.strong (x ∘ pose5) h5 e2 e3 (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169light__RRRRFb.strong (x ∘ pose5) h5 e2 e3 (reverseR e0) (reverseR e1)
  · exact Reuse.reuse flip5 hp fun h5 => Deg.G1169light__RRRRFb.strong (x ∘ pose5) h5 e2 e3 (reverseR e0) (reverseR e1)
  · exact Deg.G1169light__RRRRFb.strong x hp e2 e3 e4 e5
end Glued1169
theorem energy1169 (p : Configuration 11) (hc : Registered.Cell 1169 p) : comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G1169broadLLLLLLFb.link t ht] at hp
  rw [← energy_reindex p σ]
  exact Glued1169.uniform _ hp
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.Glued1169.uniform
#print axioms Thomson.Graph18.Joined.energy1169
