import Mesh426aRRRRFbP0
import Mesh426uLLLLR_FbP0
import Mesh426uLRLRR_FbP1
import Mesh426bLLLLLLFbP0
import Mesh426bLLLRRLFbP1
import Mesh426bLLLRRRFbP2
import Mesh426bLRLRLLFbP0
import Mesh426bLRRRLLFbP1
import Mesh426bLRRRLRFbP1
import Mesh426bLRRRRLFbP1
import Mesh426bLRRRRRFbP1
import Mesh426saveLLLRLLx01t70LFbP1
import Mesh426saveLLLRLLx01t70RFbP1
import Mesh426probeLLLRLRx000LFbP0
import Mesh426probeLLLRLRx100LFbP0
import Mesh426probeLLLRLRx100RFbP1
import Mesh426probeLLRRLLx000LFbP0
import Mesh426probeLLRRLLx100LFbP1
import Mesh426probeLLRRLLx100RFbP0
import Mesh426probeLLRRLRx000LFbP1
import Mesh426saveLLRRLRx10t80LFbP1
import Mesh426saveLLRRLRx10t80RFbP1
import Mesh426probeLLRRRRx000LFbP0
import Mesh426probeLLRRRRx000RFbP0
import Mesh426probeLRLRLRx000LFbP0
import Mesh426probeLRLRLRx000RFbP0
import Mesh426probeLRRLLLx001LFbP0
import Mesh426m2n2t105LFbP1
import Mesh426m2n2t105RFbP0
import Mesh426probeLRRLLRx000LFbP1
import Mesh426probeLRRLLRx100LFbP1
import Mesh426saveLRRLLRx23t90LFbP1
import Mesh426saveLRRLLRx23t90RFbP1
import Mesh426probeLRRLRRx000LFbP0
import Mesh426probeLRRLRRx000RFbP0
import MeshReuse
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
namespace Glued426
private theorem reverseL {x y : Fin 3 → ℝ} {t : ℝ} (h : dot x y ≤ t) : dot y x ≤ t := by rw [Thomson.dot_comm]; exact h
private theorem reverseR {x y : Fin 3 → ℝ} {t : ℝ} (h : t ≤ dot x y) : t ≤ dot y x := by rw [Thomson.dot_comm]; exact h
private def pose0 : Reuse.Pose := ((Equiv.swap 2 3).trans ((Equiv.swap 6 8).trans (Equiv.swap 7 9)))
private theorem flip0 : Reuse.check Deg.G426aRRRRFb.mesh pose0 = true := by decide +kernel
private def pose1 : Reuse.Pose := ((Equiv.swap 0 1).trans ((Equiv.swap 4 5).trans ((Equiv.swap 6 7).trans (Equiv.swap 8 9))))
private theorem flip1 : Reuse.check Deg.G426aRRRRFb.mesh pose1 = true := by decide +kernel
private def pose2 : Reuse.Pose := ((Equiv.swap 0 1).trans ((Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans ((Equiv.swap 6 9).trans (Equiv.swap 7 8)))))
private theorem flip2 : Reuse.check Deg.G426aRRRRFb.mesh pose2 = true := by decide +kernel
private theorem branchLLLRLL (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e2 : dot (q 3) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e3 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : dot (q 7) (q 9) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    : comparisonU < energy q := by
  rcases le_total (dot (q 2) (q 5)) (((-7:ℤ):ℝ)/(100:ℤ)) with cut0|cut0
  · exact Deg.G426saveLLLRLLx01t70LFb.strong q hp e0 cut0 e2 e3 e4 e5
  exact Deg.G426saveLLLRLLx01t70RFb.strong q hp e0 cut0 e2 e3 e4 e5 e1
private theorem branchLLLRLR (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e2 : dot (q 3) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e3 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 7) (q 9))
    : comparisonU < energy q := by
  rcases le_total (dot (q 0) (q 2)) (((71:ℤ):ℝ)/(500:ℤ)) with cut0|cut0
  · exact Deg.G426probeLLLRLRx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 6) (q 7)) (((49:ℤ):ℝ)/(250:ℤ)) with cut1|cut1
  · exact Deg.G426probeLLLRLRx100LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1
  exact Deg.G426probeLLLRLRx100RFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1
private theorem branchLLRRLL (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e2 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 4))
    (e3 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : dot (q 7) (q 9) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    : comparisonU < energy q := by
  rcases le_total (dot (q 6) (q 7)) (((37:ℤ):ℝ)/(125:ℤ)) with cut0|cut0
  · exact Deg.G426probeLLRRLLx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 0) (q 3)) (((341:ℤ):ℝ)/(1000:ℤ)) with cut1|cut1
  · exact Deg.G426probeLLRRLLx100LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1
  rcases le_total (dot (q 1) (q 3)) (((341:ℤ):ℝ)/(1000:ℤ)) with cut2|cut2
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426probeLLRRLLx100LFb.strong (q ∘ pose1) oh1 e1 e0 e3 e2 e5 e4 (reverseR cut0) cut2
  exact Deg.G426probeLLRRLLx100RFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1 cut2
private theorem branchLLRRLR (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e2 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 4))
    (e3 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 7) (q 9))
    : comparisonU < energy q := by
  rcases le_total (dot (q 6) (q 7)) (((29:ℤ):ℝ)/(200:ℤ)) with cut0|cut0
  · exact Deg.G426probeLLRRLRx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 2) (q 4)) (((-2:ℤ):ℝ)/(25:ℤ)) with cut1|cut1
  · exact Deg.G426saveLLRRLRx10t80LFb.strong q hp cut1 e1 e2 e3 e4 e5 cut0
  exact Deg.G426saveLLRRLRx10t80RFb.strong q hp cut1 e1 e2 e3 e4 e5 cut0 e0
private theorem branchLLRRRR (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : dot (q 2) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e2 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 4))
    (e3 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 6) (q 8))
    (e5 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 7) (q 9))
    : comparisonU < energy q := by
  rcases le_total (dot (q 6) (q 7)) (((71:ℤ):ℝ)/(500:ℤ)) with cut0|cut0
  · exact Deg.G426probeLLRRRRx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  exact Deg.G426probeLLRRRRx000RFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
private theorem branchLRLRLR (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 2) (q 5))
    (e2 : dot (q 3) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e3 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 5))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 7) (q 9))
    : comparisonU < energy q := by
  rcases le_total (dot (q 0) (q 2)) (((181:ℤ):ℝ)/(1000:ℤ)) with cut0|cut0
  · exact Deg.G426probeLRLRLRx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 0) (q 3)) (((181:ℤ):ℝ)/(1000:ℤ)) with cut1|cut1
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426probeLRLRLRx000LFb.strong (q ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseR e5) cut1
  exact Deg.G426probeLRLRLRx000RFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1
private theorem branchLRRLLL (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 2) (q 5))
    (e2 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 4))
    (e3 : dot (q 3) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : dot (q 7) (q 9) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    : comparisonU < energy q := by
  rcases le_total (dot (q 0) (q 3)) (((129:ℤ):ℝ)/(500:ℤ)) with cut0|cut0
  · exact Deg.G426probeLRRLLLx001LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 1) (q 2)) (((129:ℤ):ℝ)/(500:ℤ)) with cut1|cut1
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426probeLRRLLLx001LFb.strong (q ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseL e4) cut1
  rcases le_total (dot (q 2) (q 4)) (((-21:ℤ):ℝ)/(200:ℤ)) with cut2|cut2
  · exact Deg.G426m2n2t105LFb.strong q hp cut2 e3 e4 e5 cut0 cut1 e1 e2
  rcases le_total (dot (q 3) (q 5)) (((-21:ℤ):ℝ)/(200:ℤ)) with cut3|cut3
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426m2n2t105LFb.strong (q ∘ pose2) oh2 cut3 e0 (reverseL e5) (reverseL e4) cut1 cut0 e2 e1
  exact Deg.G426m2n2t105RFb.strong q hp cut2 cut3 e4 e5 cut0 cut1 e1 e2 e0 e3
private theorem branchLRRLLR (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 2) (q 5))
    (e2 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 4))
    (e3 : dot (q 3) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e4 : dot (q 6) (q 8) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e5 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 7) (q 9))
    : comparisonU < energy q := by
  rcases le_total (dot (q 0) (q 3)) (((241:ℤ):ℝ)/(1000:ℤ)) with cut0|cut0
  · exact Deg.G426probeLRRLLRx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 3) (q 9)) (((53:ℤ):ℝ)/(200:ℤ)) with cut1|cut1
  · exact Deg.G426probeLRRLLRx100LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1
  rcases le_total (dot (q 3) (q 5)) (((-9:ℤ):ℝ)/(100:ℤ)) with cut2|cut2
  · exact Deg.G426saveLRRLLRx23t90LFb.strong q hp e0 e1 e2 cut2 e4 e5 cut0 cut1
  exact Deg.G426saveLRRLLRx23t90RFb.strong q hp e0 e1 e2 cut2 e4 e5 cut0 cut1 e3
private theorem branchLRRLRR (q : Configuration 11) (hp : physical q Deg.G426aRRRRFb.mesh)
    (e0 : dot (q 2) (q 4) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e1 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 2) (q 5))
    (e2 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 3) (q 4))
    (e3 : dot (q 3) (q 5) ≤ ((51:ℤ):ℝ)/(1000:ℤ))
    (e4 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 6) (q 8))
    (e5 : ((51:ℤ):ℝ)/(1000:ℤ) ≤ dot (q 7) (q 9))
    : comparisonU < energy q := by
  rcases le_total (dot (q 0) (q 3)) (((71:ℤ):ℝ)/(500:ℤ)) with cut0|cut0
  · exact Deg.G426probeLRRLRRx000LFb.strong q hp e0 e1 e2 e3 e4 e5 cut0
  rcases le_total (dot (q 1) (q 2)) (((71:ℤ):ℝ)/(500:ℤ)) with cut1|cut1
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426probeLRRLRRx000LFb.strong (q ∘ pose2) oh2 e3 e2 e1 e0 (reverseR e5) (reverseR e4) cut1
  exact Deg.G426probeLRRLRRx000RFb.strong q hp e0 e1 e2 e3 e4 e5 cut0 cut1
theorem uniform (x : Configuration 11) (hp : physical x Deg.G426aRRRRFb.mesh) : comparisonU < energy x := by
  rcases le_total (dot (x 2) (x 4)) (((51:ℤ):ℝ)/(1000:ℤ)) with e0|e0 <;>
  rcases le_total (dot (x 2) (x 5)) (((51:ℤ):ℝ)/(1000:ℤ)) with e1|e1 <;>
  rcases le_total (dot (x 3) (x 4)) (((51:ℤ):ℝ)/(1000:ℤ)) with e2|e2 <;>
  rcases le_total (dot (x 3) (x 5)) (((51:ℤ):ℝ)/(1000:ℤ)) with e3|e3 <;>
  rcases le_total (dot (x 6) (x 8)) (((51:ℤ):ℝ)/(1000:ℤ)) with e4|e4 <;>
  rcases le_total (dot (x 7) (x 9)) (((51:ℤ):ℝ)/(1000:ℤ)) with e5|e5
  · exact Deg.G426bLLLLLLFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426uLLLLR_Fb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5
  · exact Deg.G426uLLLLR_Fb.strong x hp e0 e1 e2 e3 e4
  · exact Deg.G426uLLLLR_Fb.strong x hp e0 e1 e2 e3 e4
  · exact branchLLLRLL x hp e0 e1 e2 e3 e4 e5
  · exact branchLLLRLR x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426bLLLRRLFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426bLLLRRRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip1 hp fun oh1 => branchLLLRLL (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLLLRRLFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => branchLLLRLR (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLLLRRRFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact branchLLRRLL x hp e0 e1 e2 e3 e4 e5
  · exact branchLLRRLR x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip1 hp fun oh1 => branchLLRRLR (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact branchLLRRRR x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip0 hp fun oh0 => branchLLLRLL (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseL e5)
  · exact Reuse.reuse flip0 hp fun oh0 => branchLLLRLR (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseR e5)
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426bLLLRRLFb.strong (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseR e4) (reverseL e5)
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426bLLLRRRFb.strong (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseR e4) (reverseR e5)
  · exact Deg.G426bLRLRLLFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact branchLRLRLR x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426uLRLRR_Fb.strong x hp e0 e1 e2 e3 e4
  · exact Deg.G426uLRLRR_Fb.strong x hp e0 e1 e2 e3 e4
  · exact branchLRRLLL x hp e0 e1 e2 e3 e4 e5
  · exact branchLRRLLR x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip2 hp fun oh2 => branchLRRLLR (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseR e4)
  · exact branchLRRLRR x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426bLRRRLLFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426bLRRRLRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426bLRRRRLFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Deg.G426bLRRRRRFb.strong x hp e0 e1 e2 e3 e4 e5
  · exact Reuse.reuse flip2 hp fun oh2 => branchLLLRLL (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseL e4)
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426bLLLRRLFb.strong (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseR e5) (reverseL e4)
  · exact Reuse.reuse flip2 hp fun oh2 => branchLLLRLR (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseR e4)
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426bLLLRRRFb.strong (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseR e5) (reverseR e4)
  · exact Reuse.reuse flip1 hp fun oh1 => branchLRRLLL (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip0 hp fun oh0 => branchLRRLLR (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseR e5)
  · exact Reuse.reuse flip1 hp fun oh1 => branchLRRLLR (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => branchLRRLRR (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLRLRLLFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426uLRLRR_Fb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5
  · exact Reuse.reuse flip1 hp fun oh1 => branchLRLRLR (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426uLRLRR_Fb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLRRRLLFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLRRRRLFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLRRRLRFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip1 hp fun oh1 => Deg.G426bLRRRRRFb.strong (x ∘ pose1) oh1 e1 e0 e3 e2 e5 e4
  · exact Reuse.reuse flip0 hp fun oh0 => branchLLRRLL (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseL e5)
  · exact Reuse.reuse flip0 hp fun oh0 => branchLLRRLR (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseR e5)
  · exact Reuse.reuse flip2 hp fun oh2 => branchLLRRLR (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseR e4)
  · exact Reuse.reuse flip0 hp fun oh0 => branchLLRRRR (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseR e4) (reverseR e5)
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426bLRRRLLFb.strong (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseL e5)
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426bLRRRLRFb.strong (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseL e4) (reverseR e5)
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426bLRRRRLFb.strong (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseR e4) (reverseL e5)
  · exact Reuse.reuse flip0 hp fun oh0 => Deg.G426bLRRRRRFb.strong (x ∘ pose0) oh0 e2 e3 e0 e1 (reverseR e4) (reverseR e5)
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426bLRRRLLFb.strong (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseL e4)
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426bLRRRRLFb.strong (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseR e5) (reverseL e4)
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426bLRRRLRFb.strong (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseL e5) (reverseR e4)
  · exact Reuse.reuse flip2 hp fun oh2 => Deg.G426bLRRRRRFb.strong (x ∘ pose2) oh2 e3 e2 e1 e0 (reverseR e5) (reverseR e4)
  · exact Deg.G426aRRRRFb.strong x hp e0 e1 e2 e3
  · exact Deg.G426aRRRRFb.strong x hp e0 e1 e2 e3
  · exact Deg.G426aRRRRFb.strong x hp e0 e1 e2 e3
  · exact Deg.G426aRRRRFb.strong x hp e0 e1 e2 e3
end Glued426
theorem energy426 (p : Configuration 11) (hc : Registered.Cell 426 p) : comparisonU < energy p := by
  obtain ⟨t,ht,σ,hp⟩ := hc
  rw [← Deg.G426aRRRRFb.link t ht] at hp
  rw [← energy_reindex p σ]
  exact Glued426.uniform _ hp
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.Glued426.uniform
#print axioms Thomson.Graph18.Joined.energy426
