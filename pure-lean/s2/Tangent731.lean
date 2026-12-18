import Ref731
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! Tangent frame for DERIVATION.md §4. The integer hints are from seam731.frame,
rounded to the nearest grid point and padded by 1000 units. The inverse length
of r × axis is padded by 100 units. All checks cover the full Rbox intervals. -/

namespace Thomson.R731
open Matrix

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def Ebox : Fin 11 → Fin 3 → Iv := ![
    ![⟨-1000, 1000⟩, ⟨749082850707, 749082852707⟩, ⟨662476324070, 662476326070⟩],
    ![⟨-1000, 1000⟩, ⟨-70866068413, -70866066413⟩, ⟨997485838744, 997485840744⟩],
    ![⟨809391689684, 809391691684⟩, ⟨-1000, 1000⟩, ⟨-587269182085, -587269180085⟩],
    ![⟨456573589165, 456573591165⟩, ⟨889685649533, 889685651533⟩, ⟨-1000, 1000⟩],
    ![⟨-810089257133, -810089255133⟩, ⟨-1000, 1000⟩, ⟨586306571620, 586306573620⟩],
    ![⟨-559827722396, -559827720396⟩, ⟨828609027648, 828609029648⟩, ⟨-1000, 1000⟩],
    ![⟨-1000, 1000⟩, ⟨35369975786, 35369977786⟩, ⟨-999374287612, -999374285612⟩],
    ![⟨-886015326298, -886015324298⟩, ⟨-1000, 1000⟩, ⟨-463655954631, -463655952631⟩],
    ![⟨327359010213, 327359012213⟩, ⟨-944900036865, -944900034865⟩, ⟨-1000, 1000⟩],
    ![⟨717729443701, 717729445701⟩, ⟨-1000, 1000⟩, ⟨696322082672, 696322084672⟩],
    ![⟨-1000, 1000⟩, ⟨-878226142048, -878226140048⟩, ⟨-478245591863, -478245589863⟩]]

def Fbox : Fin 11 → Fin 3 → Iv := ![
    ![⟨-867770124637, -867770122637⟩, ⟨-329228081971, -329228079971⟩, ⟨372268562303, 372268564303⟩],
    ![⟨-999712881146, -999712879146⟩, ⟨23901334782, 23901336782⟩, ⟨1698061875, 1698063875⟩],
    ![⟨213721152492, 213721154492⟩, ⟨-931428777182, -931428775182⟩, ⟨294556790555, 294556792555⟩],
    ![⟨153082038519, 153082040519⟩, ⟨-78559452117, -78559450117⟩, ⟨-985085937260, -985085935260⟩],
    ![⟨237291628019, 237291630019⟩, ⟨-914439428838, -914439426838⟩, ⟨327861578957, 327861580957⟩],
    ![⟨-320365957714, -320365955714⟩, ⟨-216446765830, -216446763830⟩, ⟨-922234489497, -922234487497⟩],
    ![⟨-999997290541, -999997288541⟩, ⟨-2326829224, -2326827224⟩, ⟨-82352389, -82350389⟩],
    ![⟨-131449038351, -131449036351⟩, ⟨-958970595775, -958970593775⟩, ⟨251190263412, 251190265412⟩],
    ![⟨-158509542910, -158509540910⟩, ⟨-54915362348, -54915360348⟩, ⟨-985829108002, -985829106002⟩],
    ![⟨-332199759669, -332199757669⟩, ⟨-878861104946, -878861102946⟩, ⟨342412732863, 342412734863⟩],
    ![⟨-997156951786, -997156949786⟩, ⟨36037051428, 36037053428⟩, ⟨-66176630944, -66176628944⟩]]

private def axisIndex : Fin 11 → Fin 3 := ![0, 0, 1, 2, 1, 2, 0, 1, 2, 1, 0]

private def invLen : Fin 11 → Iv := ![
    ⟨1152378922338, 1152378922538⟩,
    ⟨1000287202215, 1000287202415⟩,
    ⟨1073619395791, 1073619395991⟩,
    ⟨1015139860486, 1015139860686⟩,
    ⟨1093566144969, 1093566145169⟩,
    ⟨1084322926957, 1084322927157⟩,
    ⟨1000002710367, 1000002710567⟩,
    ⟨1042784841738, 1042784841938⟩,
    ⟨1014374593729, 1014374593929⟩,
    ⟨1137836223975, 1137836224175⟩,
    ⟨1002851155088, 1002851155288⟩]


private def axisGrid (i : Fin 11) (k : Fin 3) : Int :=
  if k = axisIndex i then scale else 0

private def crossBoxes (a b : Fin 3 → Iv) : Fin 3 → Iv :=
  ![((a 1).mul (b 2)).sub ((a 2).mul (b 1)),
    ((a 2).mul (b 0)).sub ((a 0).mul (b 2)),
    ((a 0).mul (b 1)).sub ((a 1).mul (b 0))]

private def unscaled (i : Fin 11) : Fin 3 → Iv :=
  crossBoxes (Rbox i) (fun k => Iv.pt (axisGrid i k))

private def lengthSq (i : Fin 11) : Iv :=
  let w := unscaled i
  (((w 0).mul (w 0)).add ((w 1).mul (w 1))).add ((w 2).mul (w 2))

private def rawE (i : Fin 11) (k : Fin 3) : Iv := (invLen i).mul (unscaled i k)
private def rawF (i : Fin 11) : Fin 3 → Iv := crossBoxes (Rbox i) (rawE i)

private theorem check_invLen (i : Fin 11) :
    0 < (lengthSq i).lo ∧ 0 ≤ (invLen i).lo ∧ 0 ≤ (invLen i).hi ∧
    (invLen i).lo^2 * (lengthSq i).hi ≤ scale^3 ∧
    scale^3 ≤ (invLen i).hi^2 * (lengthSq i).lo := by
  fin_cases i <;> decide +kernel

private theorem check_Ebox (i : Fin 11) (k : Fin 3) :
    (Ebox i k).lo ≤ (rawE i k).lo ∧ (rawE i k).hi ≤ (Ebox i k).hi := by
  fin_cases i <;> fin_cases k <;> decide +kernel

private theorem check_Fbox (i : Fin 11) (k : Fin 3) :
    (Fbox i k).lo ≤ (rawF i k).lo ∧ (rawF i k).hi ≤ (Fbox i k).hi := by
  fin_cases i <;> fin_cases k <;> decide +kernel

private theorem crossBoxes_sound {a b : Fin 3 → Iv} {x y : Fin 3 → ℝ}
    (ha : ∀ k, (a k).Holds (x k)) (hb : ∀ k, (b k).Holds (y k)) :
    ∀ k, (crossBoxes a b k).Holds ((x ⨯₃ y) k) := by
  intro k
  fin_cases k
  · exact ivSub (ivMul (ha 1) (hb 2)) (ivMul (ha 2) (hb 1))
  · exact ivSub (ivMul (ha 2) (hb 0)) (ivMul (ha 0) (hb 2))
  · exact ivSub (ivMul (ha 0) (hb 1)) (ivMul (ha 1) (hb 0))

private theorem normalize_sound (i : Fin 11) (w : ℝ) (hw : (lengthSq i).Holds w) :
    ∃ c : ℝ, (invLen i).Holds c ∧ c^2*w = 1 := by
  obtain ⟨hpos,hlo,hhi,h1,h2⟩ := check_invLen i
  have hwpos : 0 < w := by
    refine lt_of_lt_of_le ?_ hw.1
    unfold val
    exact div_pos (by exact_mod_cast hpos) (by norm_num [scale])
  have hlo' := val_mono hlo
  have hhi' := val_mono hhi
  rw [show val 0 = 0 by norm_num [val]] at hlo' hhi'
  have hlow : (val (invLen i).lo)^2*w ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw.2 (sq_nonneg _)).trans ?_
    have h' : ((invLen i).lo:ℝ)^2 * ((lengthSq i).hi:ℝ) ≤ (scale:ℝ)^3 := by
      exact_mod_cast h1
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  have hhigh : 1 ≤ (val (invLen i).hi)^2*w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw.1 (sq_nonneg _))
    have h' : (scale:ℝ)^3 ≤ ((invLen i).hi:ℝ)^2 * ((lengthSq i).lo:ℝ) := by
      exact_mod_cast h2
    norm_num [val,scale] at h' ⊢
    linarith only [h']
  let c := 1 / Real.sqrt w
  have hc : 0 ≤ c := by unfold c; positivity
  have hunit : c^2*w = 1 := by
    unfold c
    rw [div_pow, Real.sq_sqrt hwpos.le, one_pow, div_mul_cancel₀ _ hwpos.ne']
  refine ⟨c, ⟨?_,?_⟩, hunit⟩
  · exact (sq_le_sq₀ hlo' hc).mp (le_of_mul_le_mul_right (hlow.trans_eq hunit.symm) hwpos)
  · exact (sq_le_sq₀ hc hhi').mp (le_of_mul_le_mul_right (hunit.trans_le hhigh) hwpos)

/-- For any normalized reference row in the stated box, construct the two
unit tangent vectors oriented as in seam731.frame. -/
theorem tangent731 (i : Fin 11) (r : Fin 3 → ℝ) (hr : ∑ k, r k ^ 2 = 1)
    (h : ∀ k, (Rbox i k).Holds (r k)) :
    ∃ e f : Fin 3 → ℝ, (∑ k, e k ^ 2 = 1) ∧ (∑ k, f k ^ 2 = 1) ∧
      (∑ k, r k*e k = 0) ∧ (∑ k, r k*f k = 0) ∧ (∑ k, e k*f k = 0) ∧
      (∀ k, (Ebox i k).Holds (e k)) ∧ ∀ k, (Fbox i k).Holds (f k) := by
  let a : Fin 3 → ℝ := fun k => val (axisGrid i k)
  let u := r ⨯₃ a
  have hu : ∀ k, (unscaled i k).Holds (u k) :=
    crossBoxes_sound h (fun k => ptH (axisGrid i k))
  have hw : (lengthSq i).Holds (u ⬝ᵥ u) := by
    rw [dotProduct, Fin.sum_univ_three]
    exact ivAdd (ivAdd (ivMul (hu 0) (hu 0)) (ivMul (hu 1) (hu 1))) (ivMul (hu 2) (hu 2))
  obtain ⟨c,hc,hunit⟩ := normalize_sound i _ hw
  let e := c • u
  let f := r ⨯₃ e
  have hr' : r ⬝ᵥ r = 1 := by simpa only [dotProduct,pow_two] using hr
  have he : e ⬝ᵥ e = 1 := by
    unfold e
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact hunit
  have hre : r ⬝ᵥ e = 0 := by
    unfold e u
    rw [dotProduct_smul, dot_self_cross, smul_zero]
  have hf : f ⬝ᵥ f = 1 := by
    unfold f
    rw [cross_dot_cross, hr', he, hre, zero_mul, sub_zero, one_mul]
  have hebox : ∀ k, (rawE i k).Holds (e k) := fun k => ivMul hc (hu k)
  have hfbox : ∀ k, (rawF i k).Holds (f k) := crossBoxes_sound h hebox
  refine ⟨e,f,?_,?_,hre,dot_self_cross r e,dot_cross_self r e,?_,?_⟩
  · simpa only [dotProduct,pow_two] using he
  · simpa only [dotProduct,pow_two] using hf
  · intro k
    obtain ⟨hl,hu'⟩ := check_Ebox i k
    exact ⟨(val_mono hl).trans (hebox k).1, (hebox k).2.trans (val_mono hu')⟩
  · intro k
    obtain ⟨hl,hu'⟩ := check_Fbox i k
    exact ⟨(val_mono hl).trans (hfbox k).1, (hfbox k).2.trans (val_mono hu')⟩

end Thomson.R731

#print axioms Thomson.R731.tangent731
#check Thomson.R731.tangent731
