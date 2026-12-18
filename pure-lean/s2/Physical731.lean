import Tree731
import MatchTables731
import Angle731
import Frame731
import Frame731Pose
import Frame731Transfer

namespace Thomson.R731
open Finset
set_option maxHeartbeats 1200000
noncomputable section
abbrev Sites := Fin 11 → Fin 3 → ℝ
def Ready : Prop := ∀ i : Fin 11, ∃ a : Table, tabOK i a ∧
  ∀ q : Fin 4, ∃ h : Branch, h.ok i q a allT allV = true

theorem frame731 (ready : Ready) (X R : Sites)
    (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (hR : ∀ i, ∑ k, R i k ^ 2 = 1)
    (hb : ∀ i k, (Rbox i k).Holds (R i k))
    (hs : ∀ k l, (∑ i, X i k * R i l) = ∑ i, X i l * R i k)
    (hpsd : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, v k * v l * (∑ i, X i k * R i l))
    (ha : frSq (frA X) ≤ 0.28273^2)
    (cap : ∀ i j, i ≠ j → (∑ k, X i k*X j k) ≤ 0.566898)
    (far : ((1170599/1600000:ℝ)-7/10^15)^2 ≤
      ∑ i, (Real.arccos (1-(∑ k, (X i k - R i k)^2)/2))^2) :
    frIP X R ≤ 13.81545 := by
  obtain ⟨hl,hg,hw⟩ := refRegistration R hb
  rcases le_total 3 (frD X R) with hd|hd
  · exact fr_large X R hX hR hs ha hg hpsd hd
  have he (i : Fin 11) : 0 ≤ frEta X R i :=
    (sum_nonneg fun z _ => mul_nonneg (hw z) (sq_nonneg _)).trans
      (hl (fun k => X i k - R i k))
  let z : Fin 11 → ℝ := fun i => ∑ k, (X i k - R i k)^2
  obtain ⟨i,_,hi⟩ := exists_max_image univ z univ_nonempty
  refine (fr_bound X R hX hR hs ha hg he i).trans ?_
  by_cases hds : 0.523 ≤ frD X R
  · exact (frMono hds hd (he i)).trans (by norm_num [frF])
  have geom : Geo (z i) (frD X R) := by
    intro u m hx hu hm hm2 hq
    exact geo_bound z (frD X R) u m (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun j => (hi j (mem_univ _)).trans hx) rfl hu hm hm2 far hq
  rcases le_total (z i) 0.37 with ht|ht
  · have hm := geom 0.37 0.5212822 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (frMono hm hd (he i)).trans (by norm_num [frF])
  have hc (j) (hj : j ≠ i) := cap i j (Ne.symm hj)
  have hu : z i < 0.47 := tqPhysicalSmall X R i hX hR hs (refFrame R hb) hc (not_le.mp hds)
  obtain ⟨e,f,eh,fh,re,rf,ef,eb,fb⟩ := tangent731 i (R i) (hR i) (hb i)
  obtain ⟨q,v,hv,hv',hx⟩ := circle_cover (R i) e f (X i) (z i) (hR i) eh fh
    (hX i) re rf ef rfl ht hu.le
  obtain ⟨a,htab,ho⟩ := ready i
  obtain ⟨tree,ok⟩ := ho q
  have Ht : allT.Holds (z i) := by
    norm_num [allT,Iv.Holds,val,scale]
    constructor <;> linarith only [ht,hu]
  have Hv : allV.Holds v := by
    norm_num [allV,Iv.Holds,val,scale]
    exact ⟨hv,hv'⟩
  exact branch_sound (tableFits htab hb eb fb) hw hl hx ht hu.le hd
    (tqPhysical X R i hX hR hs (refFrame R hb) hc) geom tree Ht Hv ok

def Qdist (X R : Sites) : ℝ :=
  (∑ i, ∑ j, ((∑ k, X i k * X j k) - (∑ k, R i k * R j k))^2)/2

def S2 (X : Sites) : ℝ := 3/2 * frSq (frA X)

theorem poseGram (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ l m, (∑ k, B k l * B k m) = if l = m then 1 else 0) (x y : Fin 3 → ℝ) :
    (∑ k, (∑ l, B k l * x l)*(∑ m, B k m * y m)) = ∑ l, x l * y l := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  have e (m : Fin 3) : (∑ k, B k l * x l * (B k m * y m)) =
      (if l = m then 1 else 0) * (x l * y m) := by
    rw [← hB, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp [e,ite_mul]

theorem posed_bound (ready : Ready) (X R : Sites)
    (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (hR : ∀ i, ∑ k, R i k ^ 2 = 1)
    (hb : ∀ i k, (Rbox i k).Holds (R i k))
    (ha : S2 X ≤ 0.119900252590087)
    (cap : ∀ i j, i ≠ j → (∑ k, X i k*X j k) ≤ 0.566898)
    (far : ∀ B : Fin 3 → Fin 3 → ℝ,
     (∀ l m, (∑ k, B k l * B k m) = if l = m then 1 else 0) →
     (∀ i, ∑ k, (∑ l, B k l * X i l)^2 = 1) →
     ((1170599/1600000:ℝ)-7/10^15)^2 ≤
       ∑ i, (Real.arccos (1-(∑ k, ((∑ l, B k l * X i l) - R i k)^2)/2))^2) :
    frIP X R ≤ 13.81545 ∧ 1.70243 ≤ Qdist X R := by
  obtain ⟨B,hB,hs,hp⟩ := fr_pose X R
  let Y : Sites := fun i k => ∑ l, B k l * X i l
  have hy (i j) : (∑ k, Y i k * Y j k) = ∑ k, X i k * X j k := poseGram B hB _ _
  have hY (i) : ∑ k, Y i k ^ 2 = 1 := by
    simpa only [sq] using (hy i i).trans
      (show (∑ k, X i k * X i k) = 1 by simpa only [sq] using hX i)
  have hA : frSq (frA Y) ≤ 0.28273^2 := by
    rw [fr_sq_of_gram Y X hY hX hy]
    unfold S2 at ha
    linarith
  have hi := frame731 ready Y R hY hR hb hs hp hA
    (fun i j hj => (hy i j).trans_le (cap i j hj)) (far B hB hY)
  rw [fr_ip_of_gram Y X R hy] at hi
  exact ⟨hi,fr_dist_sq X R hX hR hi⟩
end
end Thomson.R731
#print axioms Thomson.R731.posed_bound
