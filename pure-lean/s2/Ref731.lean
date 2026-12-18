import ArcBridge731
import Interval731

/-! Closed-box reference estimates for DERIVATION.md §§1,4. The coordinates
come from seam731.R, rounded out to 10⁻¹² with a further ten units of padding.
The weight and vector hints are the rounded LDL expansion of M − 10⁻⁸ I.
Each bound is checked on the full product of the 33 closed intervals. -/

namespace Thomson.R731
open Finset

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Rbox : Fin 11 → Fin 3 → Iv := ![
    ![⟨496965806181, 496965806202⟩, ⟨-574877162523, -574877162502⟩, ⟨650031718830, 650031718851⟩],
    ![⟨-23961579042, -23961579021⟩, ⟨-997199441766, -997199441745⟩, ⟨-70845720369, -70845720348⟩],
    ![⟨-546999414637, -546999414616⟩, ⟨-363923666321, -363923666300⟩, ⟨-753890711916, -753890711895⟩],
    ![⟨-876416822043, -876416822022⟩, ⟨449764222528, 449764222549⟩, ⟨-172063064563, -172063064542⟩],
    ![⟨536141846794, 536141846815⟩, ⟨404722785133, 404722785154⟩, ⟨740777555866, 740777555887⟩],
    ![⟨-764171823710, -764171823689⟩, ⟨-516292432298, -516292432277⟩, ⟨386631023353, 386631023374⟩],
    ![⟨-2328285074, -2328285053⟩, ⟨999371577839, 999371577860⟩, ⟨35369880906, 35369880927⟩],
    ![⟨-444632425636, -444632425615⟩, ⟨283505552591, 283505552612⟩, ⟨849662643470, 849662643491⟩],
    ![⟨931509958552, 931509958573⟩, ⟨322720041683, 322720041704⟩, ⟨-167752710237, -167752710216⟩],
    ![⟨611970395148, 611970395169⟩, ⟨-477077729497, -477077729476⟩, ⟨-630784492114, -630784492093⟩],
    ![⟨75352607764, 75352607785⟩, ⟨476885915101, 476885915122⟩, ⟨-875729300919, -875729300898⟩]]
def refWi : Fin 3 → Int := ![77373952478, 108946638764, 15075898]
def refVi : Fin 3 → Fin 3 → Int := ![
    ![1000000000000, 915317509406, 45028236678],
    ![0, 1000000000000, 884290925847],
    ![0, 0, 1000000000000]]

private def refSum3 (a : Fin 3 → Iv) : Iv :=
  (a 0).add ((a 1).add (a 2))

private theorem refSum3_holds (a : Fin 3 → Iv) (x : Fin 3 → ℝ)
    (h : ∀ i, (a i).Holds (x i)) : (refSum3 a).Holds (∑ i, x i) := by
  simp [Fin.sum_univ_succ]
  exact ivAdd (h 0) (ivAdd (h 1) (h 2))


private def refSum11 (a : Fin 11 → Iv) : Iv :=
  (a 0).add ((a 1).add ((a 2).add ((a 3).add ((a 4).add ((a 5).add ((a 6).add ((a 7).add ((a 8).add ((a 9).add (a 10))))))))))

private theorem refSum11_holds (a : Fin 11 → Iv) (x : Fin 11 → ℝ)
    (h : ∀ i, (a i).Holds (x i)) : (refSum11 a).Holds (∑ i, x i) := by
  simp [Fin.sum_univ_succ]
  exact ivAdd (h 0) (ivAdd (h 1) (ivAdd (h 2) (ivAdd (h 3) (ivAdd (h 4) (ivAdd (h 5) (ivAdd (h 6) (ivAdd (h 7) (ivAdd (h 8) (ivAdd (h 9) (h 10))))))))))


noncomputable def refW (z : Fin 3) : ℝ := val (refWi z)
noncomputable def refV (z k : Fin 3) : ℝ := val (refVi z k)

private def refRawA (k l : Fin 3) : Iv :=
  (refSum11 fun j => (Rbox j k).mul (Rbox j l)).sub
    (if k = l then ⟨3666666666666, 3666666666667⟩ else Iv.pt 0)

private def refAbox : Fin 3 → Fin 3 → Iv := ![
    ![⟨-34796038022, -34796037022⟩, ⟨70821732975, 70821733975⟩, ⟨3484012145, 3484013145⟩],
    ![⟨70821732975, 70821733975⟩, ⟨61601020960, 61601021960⟩, ⟨99529501337, 99529502337⟩],
    ![⟨3484012145, 3484013145⟩, ⟨99529501337, 99529502337⟩, ⟨-26804984438, -26804983438⟩]]

private def refError (k l : Fin 3) : Iv :=
  let ld := refSum3 fun z =>
    ((Iv.pt (refWi z)).mul (Iv.pt (refVi z k))).mul (Iv.pt (refVi z l))
  let shift := if k = l then Iv.pt 112170000000 else Iv.pt 0
  let bias := if k = l then Iv.pt 10000 else Iv.pt 0
  (((refAbox k l).add shift).sub ld).sub bias

private def refSqbox : Iv :=
  refSum3 fun k => refSum3 fun l => (refAbox k l).mul (refAbox k l)

private theorem refGram_checked (k l : Fin 3) :
    (refAbox k l).lo ≤ (refRawA k l).lo ∧ (refRawA k l).hi ≤ (refAbox k l).hi := by
  fin_cases k <;> fin_cases l <;> decide +kernel

private theorem refError_checked (k l : Fin 3) :
    -1000 ≤ (refError k l).lo ∧ (refError k l).hi ≤ 1000 := by
  fin_cases k <;> fin_cases l <;> decide +kernel

private theorem refSq_checked : refSqbox.hi ≤ 35592000000 := by decide +kernel

private theorem refW_nonneg (z : Fin 3) : 0 ≤ refW z := by
  have h : 0 ≤ refWi z := by fin_cases z <;> decide +kernel
  exact (show (0:ℝ) = val 0 by norm_num [val]).le.trans (val_mono h)

private theorem refA_holds (R : Fin 11 → Fin 3 → ℝ)
    (hr : ∀ i k, (Rbox i k).Holds (R i k)) (k l : Fin 3) :
    (refAbox k l).Holds (frA R k l) := by
  have h : (refRawA k l).Holds (frA R k l) := by
    apply ivSub
    · exact refSum11_holds _ _ fun j => ivMul (hr j k) (hr j l)
    · split <;> norm_num [Iv.Holds, Iv.pt, val, scale]
  obtain ⟨hl,hu⟩ := refGram_checked k l
  exact ⟨(val_mono hl).trans h.1, h.2.trans (val_mono hu)⟩

private theorem refSq_upper (R : Fin 11 → Fin 3 → ℝ)
    (ha : ∀ k l, (refAbox k l).Holds (frA R k l)) : frSq (frA R) ≤ 0.035592 := by
  have h : refSqbox.Holds (frSq (frA R)) := by
    unfold refSqbox frSq
    simp only [sq]
    exact refSum3_holds _ _ fun k => refSum3_holds _ _ fun l => ivMul (ha k l) (ha k l)
  exact (h.2.trans (val_mono refSq_checked)).trans (by norm_num [val, scale])

private noncomputable def refL (k l : Fin 3) : ℝ :=
  ∑ z, refW z * refV z k * refV z l

private noncomputable def refE (R : Fin 11 → Fin 3 → ℝ) (k l : Fin 3) : ℝ :=
  frA R k l + (if k = l then 0.11217 else 0) - refL k l -
    (if k = l then 0.00000001 else 0)

private theorem refError_bound (R : Fin 11 → Fin 3 → ℝ)
    (ha : ∀ k l, (refAbox k l).Holds (frA R k l)) (k l : Fin 3) :
    -0.000000001 ≤ refE R k l ∧ refE R k l ≤ 0.000000001 := by
  have h : (refError k l).Holds (refE R k l) := by
    unfold refError refE
    refine ivSub (ivSub (ivAdd (ha k l) ?_) ?_) ?_
    · split <;> norm_num [Iv.Holds, Iv.pt, val, scale]
    · exact refSum3_holds _ _ fun z =>
        ivMul (ivMul (ptH (refWi z)) (ptH (refVi z k))) (ptH (refVi z l))
    · split <;> norm_num [Iv.Holds, Iv.pt, val, scale]
  obtain ⟨hl,hu⟩ := refError_checked k l
  have hl' := (val_mono hl).trans h.1
  have hu' := h.2.trans (val_mono hu)
  norm_num [val, scale] at hl' hu' ⊢
  exact ⟨hl', hu'⟩

/-- Uniform comparison for each ordered pair, including the diagonal. -/
private theorem refPair (x y e : ℝ) (he : -0.000000001 ≤ e ∧ e ≤ 0.000000001) :
    -(0.000000001 / 2) * (x^2 + y^2) ≤ x * y * e := by
  rcases le_total 0 (x * y) with h|h
  · linarith only [mul_le_mul_of_nonneg_left he.1 h, sq_nonneg (x-y)]
  · linarith only [mul_le_mul_of_nonpos_left he.2 h, sq_nonneg (x+y)]

private theorem refPSD (R : Fin 11 → Fin 3 → ℝ)
    (ha : ∀ k l, (refAbox k l).Holds (frA R k l)) (y : Fin 3 → ℝ) :
    0 ≤ ∑ k, ∑ l, y k * y l * (frA R k l + (if k = l then 0.11217 else 0) - refL k l) := by
  let b (k l : Fin 3) :=
    (if k = l then 0.00000001 * y k ^ 2 else 0) - (0.000000001 / 2) * (y k^2 + y l^2)
  have h0 : 0 ≤ ∑ k, ∑ l, b k l := by
    have hs : 0 ≤ ∑ k, y k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [b, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith only [hs]
  refine h0.trans (sum_le_sum fun k _ => sum_le_sum fun l _ => ?_)
  have hp := refPair (y k) (y l) _ (refError_bound R ha k l)
  unfold refE at hp
  unfold b
  by_cases hkl : k = l
  · subst l
    simp only [if_true] at hp ⊢
    linarith only [hp]
  · simp only [if_neg hkl] at hp ⊢
    linarith only [hp]

private theorem refLDL (R : Fin 11 → Fin 3 → ℝ)
    (ha : ∀ k l, (refAbox k l).Holds (frA R k l)) : arcLDL R refW refV := by
  intro y
  have hsum : (∑ z, refW z * (arcDot (refV z) y)^2) =
      ∑ k, ∑ l, y k * y l * refL k l := by
    simp only [refL, arcDot, sq, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
    ring
  rw [hsum]
  have hp := refPSD R ha y
  simp only [mul_sub, sum_sub_distrib] at hp
  exact sub_nonneg.mp hp

/-- Conditional registration for the reference array. No unit-vector or
alignment hypotheses are needed once all 33 coordinate bounds hold. -/
theorem refRegistration (R : Fin 11 → Fin 3 → ℝ)
    (hr : ∀ i k, (Rbox i k).Holds (R i k)) :
    arcLDL R refW refV ∧ frSq (frA R) ≤ 0.035592 ∧ ∀ z, 0 ≤ refW z := by
  have ha := refA_holds R hr
  exact ⟨refLDL R ha, refSq_upper R ha, refW_nonneg⟩

/-- The torque inequality can use the same coordinate enclosure. -/
theorem refFrame (R : Fin 11 → Fin 3 → ℝ)
    (hr : ∀ i k, (Rbox i k).Holds (R i k)) :
    ∀ y : Fin 3 → ℝ, (11 / 3 - 0.11217) * (∑ k, y k ^ 2) ≤
      ∑ j, (∑ k, R j k * y k) ^ 2 :=
  arcLDL_frame R refW refV (refRegistration R hr).1 refW_nonneg

#print axioms refRegistration
#print axioms refFrame
#check refRegistration

end Thomson.R731
