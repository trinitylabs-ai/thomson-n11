import ShellPhysicalLink
import ShellPhysicalChartInt
import CapChain
import ShellPhysicalNormInt
import ShellPhysical
import BatchCore
import ShellPhysicalArc
import ShellPhysicalTightInt
import ShellPhysicalWindowsInt

-- Begin ShellPhysicalTransfer.lean

/-! Energy transfer is guarded by separation of the actual configuration.
No stationarity claim is made at a projected point. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 1600000

namespace Transfer
def chord (x y : Fin 3 → ℝ) := Real.sqrt (sqDistance x y)
def speed (x : Fin 3 → ℝ) := Real.sqrt (∑ k, x k ^ 2)
def expRow (c x : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  Real.cos (speed x) * c k + Real.sinc (speed x) * x k

theorem chord_sq (x y : Fin 3 → ℝ) : chord x y ^ 2 = sqDistance x y :=
  Real.sq_sqrt (sqDistance_nonneg _ _)

theorem chord_triangle (x y z : Fin 3 → ℝ) : chord x z ≤ chord x y + chord y z := by
  have h1 : 0 ≤ chord x y := Real.sqrt_nonneg _
  have h2 : 0 ≤ chord y z := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (add_nonneg h1 h2)
  rw [chord_sq]
  exact sqDistance_triangle _ _ _ _ _ h1 h2 (chord_sq _ _).ge (chord_sq _ _).ge

theorem chord_le {x y : Fin 3 → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ k, |x k - y k| ≤ δ) : chord x y ≤ 2*δ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [chord_sq]
  calc
    sqDistance x y ≤ ∑ _k : Fin 3, δ ^ 2 := Finset.sum_le_sum fun k _ =>
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h k) _)
    _ ≤ (2*δ)^2 := by
      norm_num
      nlinarith [sq_nonneg δ]

theorem speed_sub (x y : Fin 3 → ℝ) :
    |speed x - speed y| ≤ chord x y := by
  have he (a : Fin 3 → ℝ) : speed a = chord a 0 := by simp [speed, chord, sqDistance]
  rw [he x, he y]
  have h := chord_triangle y x 0
  have hc : chord y x = chord x y := by unfold chord; rw [sqDistance_comm]
  rw [hc] at h
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [chord_triangle x y 0]⟩

theorem coord_speed (x : Fin 3 → ℝ) (k : Fin 3) : |x k| ≤ speed x := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)

theorem sinc_delta (a b : ℝ) : |Real.sinc a - Real.sinc b| * |a| ≤ 2 * |a-b| := by
  rw [mul_comm, ← abs_mul, show a * (Real.sinc a - Real.sinc b) =
       Real.sin a - Real.sin b - (a - b) * Real.sinc b by
          rw [← angle_sinc a, ← angle_sinc b]
          ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, two_mul]
  exact add_le_add (Real.abs_sin_sub_sin_le _ _)
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _))

theorem exp_error {a b x y : Fin 3 → ℝ} {δ η : ℝ}
    (hd : 0 ≤ δ) (hb : ∀ k, |b k| ≤ 1)
    (hc : ∀ k, |a k - b k| ≤ η) (hv : ∀ k, |x k - y k| ≤ δ)
    (k : Fin 3) : |expRow a x k - expRow b y k| ≤ η + 7 * δ := by
  have hs := (speed_sub x y).trans (chord_le hd hv)
  have ht := Real.abs_cos_sub_cos_le (speed x) (speed y)
  have hu : |x k| ≤ |speed x| := (coord_speed x k).trans (le_abs_self _)
  have h1 := mul_le_mul (Real.abs_cos_le_one (speed x)) (hc k)
    (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul (ht.trans hs) (hb k) (abs_nonneg _) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left hu (abs_nonneg (Real.sinc (speed x) -
    Real.sinc (speed y)))).trans (sinc_delta _ _)
  have h4 := mul_le_mul (Real.abs_sinc_le_one (speed y)) (hv k)
    (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h1 h2 h3 h4
  unfold expRow
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1, (abs_le.mp h4).1, hs]
  · linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2, (abs_le.mp h4).2, hs]

theorem pair_price {p q : Configuration 11} {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/100)
    (h : ∀ i, chord (p i) (q i) ≤ ε)
    (i j : Fin 11) (hd : 92/100 ≤ chord (p i) (p j)) :
    1 / chord (q i) (q j) ≤ 1 / chord (p i) (p j) + 3 * ε := by
  have hj : chord (q j) (p j) ≤ ε := by
    rw [chord, sqDistance_comm]; exact h j
  have hstep : chord (p i) (p j) ≤ chord (q i) (q j) + 2 * ε := by
    linarith only [chord_triangle (p i) (q i) (p j), chord_triangle (q i) (q j) (p j), h i, hj]
  have hq : 9/10 ≤ chord (q i) (q j) := by linarith
  have hp' : 0 < chord (p i) (p j) := by linarith
  have hq' : 0 < chord (q i) (q j) := by linarith
  have hpq := mul_le_mul_of_nonneg_left
    (mul_le_mul hd hq (by norm_num) hp'.le) hε
  field_simp
  linarith only [hstep, hpq, hε]

theorem energy_price {p q : Configuration 11} {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/100)
    (h : ∀ i, chord (p i) (q i) ≤ ε)
    (hd : ∀ i j, i < j → 92/100 ≤ chord (p i) (p j)) :
    energy q ≤ energy p + 165 * ε := by
  let g : Fin 11 → Fin 11 → ℝ := fun i j => if i < j then 1 else 0
  have hc : (∑ i, ∑ j, g i j) = 55 := by
    have pair (i j : Fin 11) : g i j + g j i = 1 - (if i=j then 1 else 0) := by
      rcases lt_trichotomy i j with h'|h'|h'
      · simp [g,h', h'.not_gt, h'.ne]
      · simp [g,h']
      · simp [g,h', h'.not_gt, h'.ne']
    have both : (∑ i, ∑ j, (g i j + g j i)) = 110 := by
      simp_rw [pair, Finset.sum_sub_distrib]
      norm_num
    have flip : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := Finset.sum_comm
    simp only [Finset.sum_add_distrib,flip] at both
    linarith only [both]
  have hb : energy q ≤ energy p + ∑ i, ∑ j, g i j * (3*ε) := by
    unfold energy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [g, if_pos hij, one_mul]
      exact pair_price hε he h i j (hd i j hij)
    · simp [g, hij]
  simp only [← Finset.sum_mul, hc] at hb
  linarith only [hb]

end Transfer

namespace Registered
open Transfer
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

def coordinates (j : Fin 19) := r * Frame.pull Link.T h.flat j
def chartRadius := Real.sqrt (∑ j, h.coordinates j ^ 2)
def displacement (i : Fin 11) (k : Fin 3) := Frame.push Link.T h.coordinates (i,k)
def projected : Configuration 11 := fun i => expRow (Link.C i) (h.displacement i)

theorem inverse_exp (i : Fin 11) : expRow (corrected i) (fun k => r * h.u i k) = h.q i := by
  have hs : speed (fun k => r * h.u i k) = h.β i := by
    simp only [speed, mul_pow, ← Finset.mul_sum, h.row_sq, mul_div_cancel₀ _ (pow_ne_zero 2 h.pos.ne')]
    exact Real.sqrt_sq (h.angle_bounds i).1
  funext k
  rw [expRow, hs, h.reconstruct]
  ring

theorem displacement_error (i : Fin 11) (k : Fin 3) :
    |r * h.u i k - h.displacement i k| ≤ 66 / 10 ^ 15 := by
  have hh : h.displacement i k = r * Frame.push Link.T (Frame.pull Link.T h.flat) (i,k) := by
    simp only [displacement, Frame.push, coordinates, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hh, ← mul_sub,abs_mul,abs_of_pos h.pos]
  have H := h.table_recovery.1 (i,k)
  exact (mul_le_mul h.upper H (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem chartRadius_error : |h.chartRadius - r| ≤ 4 / 10 ^ 13 := by
  have hr : 0 ≤ h.chartRadius := Real.sqrt_nonneg _
  have h2 : h.chartRadius ^ 2 = r ^ 2 * ∑ j, Frame.pull Link.T h.flat j ^ 2 := by
    rw [chartRadius, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp only [coordinates, mul_pow, Finset.mul_sum]
  have hs : |h.chartRadius ^ 2 - r^2| ≤ r^2 * (5292 / 10 ^ 16) := by
    rw [h2, ← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h.table_recovery.2 (sq_nonneg _)
  have hc : |h.chartRadius - r| * r ≤ r^2 * (5292 / 10 ^ 16) := by
    calc
      _ ≤ |h.chartRadius - r| * |h.chartRadius + r| :=
        mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left hr).trans (le_abs_self _)) (abs_nonneg _)
      _ = |h.chartRadius ^ 2 - r^2| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := hs
  apply le_of_mul_le_mul_right _ h.pos
  refine hc.trans ?_
  calc
    _ = (r * (5292 / 10 ^ 16)) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h.upper]) h.pos.le

theorem chart_error (i : Fin 11) : chord (h.q i) (h.projected i) ≤ 1/10^12 := by
  rw [← h.inverse_exp i]
  have hb (k : Fin 3) : |Link.C i k| ≤ 1 := by
    have hh := Link.radial_le (i,k) i
    simpa only [Link.radial, if_true] using hh
  have he := exp_error (by norm_num : (0:ℝ) ≤ 66/10^15) hb
    (Link.center_error i) (h.displacement_error i)
  exact (chord_le (by norm_num) he).trans (by norm_num)

theorem price (hcap : ∀ i j, i < j → dot (p i) (p j) ≤ 283449/500000) :
    energy h.projected ≤ energy p + 165 / 10^12 := by
  have hd (i j : Fin 11) (hij : i < j) : 92/100 ≤ chord (h.q i) (h.q j) := by
    have hpair : dot (p (h.σ i)) (p (h.σ j)) ≤ 283449/500000 := by
      rcases lt_or_gt_of_ne (h.σ.injective.ne hij.ne) with hl|hg
      · exact hcap _ _ hl
      rw [dot_comm]
      exact hcap _ _ hg
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (sqDistance_nonneg _ _)]
    simp only [q, rotate, Function.comp_apply, sqDistance_lin _ h.orth]
    rw [sqDistance_eq_two_sub_dot (h.sphere _) (h.sphere _)]
    linarith only [hpair]
  have hu := energy_price (by norm_num : (0:ℝ) ≤ 1/10^12) (by norm_num) h.chart_error hd
  rw [h.energy_eq] at hu
  linarith only [hu]

end Registered

theorem band_from_projected {a b : ℝ} (ha : 0 < a) (hb : b ≤ 37/50) (hb0 : 0 ≤ b)
    (cap : ∀ p, Competitive p → ∀ i j, i < j → dot (p i) (p j) ≤ 283449/500000)
    (price : ∀ p, Competitive p → ∀ r, ∀ h : Registered p r,
      a - 4/10^13 ≤ h.chartRadius → h.chartRadius ≤ b + 4/10^13 →
      comparisonU + 165 / 10^12 ≤ energy h.projected) : RootCover.Band a b := by
  intro p hp hl hu
  obtain ⟨r, hr, hb', ⟨h⟩⟩ := registration_interval hp.1 ha hb hl hu hb0
  obtain ⟨hx,hy⟩ := abs_le.mp h.chartRadius_error
  have hh := price p hp r h (by linarith only [hr,hx]) (by linarith only [hb',hy])
  linarith only [hh, h.price (cap p hp)]
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.price
#print axioms Thomson.DelaunayHandoff.ShellPhysical.band_from_projected

-- Begin ShellPhysicalChart.lean

/-! Bind all 627 projected entries to the actual rational chart and
normalize the common direction without a division by a zero row speed. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Link
open Frame33.Source

/-- A real literal in the same sign convention as the rational archive. -/
private def signed (n : Int) : ℝ :=
  if n < 0 then -(n.natAbs : ℝ) else (n.natAbs : ℝ)

private theorem signed_eq (n : Int) : signed n = (n : ℝ) := by
  by_cases h : n < 0
  · rw [signed, if_pos h, Nat.cast_natAbs, abs_of_neg h, Int.cast_neg, neg_neg]
  · rw [signed, if_neg h, Nat.cast_natAbs, abs_of_nonneg (not_lt.mp h)]

private theorem cast_row (r : Fin 22) (j : Fin 19) :
    (num r j : ℝ) / (scale : ℝ) = N11Shell.Brow r j := by
  rw [← signed_eq (num r j)]
  have h : (scale : ℝ) = 1152921504606846976 := by norm_num [scale]
  rw [h]
  fin_cases r <;> fin_cases j <;> rfl

private theorem cast_basis (i : Fin 11) (k : Fin 3) :
    ((gg i k).left : ℝ) / (gg i k).den = N11Shell.G1 i k ∧
    ((gg i k).right : ℝ) / (gg i k).den = N11Shell.G2 i k := by
  fin_cases i <;> fin_cases k
  -- begin generated
  · change (((-1240698749130549094806282922885213303673218973247293304666161) : Int) : ℝ) / ((1640029941025936140762851857354114443587289374508150123614162 : Int) : ℝ) = (1481628401765963/1125899906842624 : ℝ) * (-30622244901602471466407821312/53267457638763532146308180573 : ℝ) ∧
      ((697191919699586806119005092124089501348978241990446076547627 : Int) : ℝ) / ((1640029941025936140762851857354114443587289374508150123614162 : Int) : ℝ) = (1481628401765963/1125899906842624 : ℝ) * (450025785496938641976232771584/905546779858980046487239069741 : ℝ) * (588634129801922696113063268397/905546779858980046487239069741 : ℝ)
    norm_num
  · change (((-63091212636927633846112230994141399699861628291943424043643) : Int) : ℝ) / ((96472349472113890633108932785536143740428786735773536683186 : Int) : ℝ) = -((1481628401765963/1125899906842624 : ℝ) * (450025785496938641976232771584/905546779858980046487239069741 : ℝ)) ∧
      (((-47440796497658343683343646862815077739400117559082930902561) : Int) : ℝ) / ((96472349472113890633108932785536143740428786735773536683186 : Int) : ℝ) = (1481628401765963/1125899906842624 : ℝ) * (-30622244901602471466407821312/53267457638763532146308180573 : ℝ) * (588634129801922696113063268397/905546779858980046487239069741 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((820014970512968070381425928677057221793644687254075061807081 : Int) : ℝ) = 0 ∧
      (((-623135178705857923958986185149325997801321189155194707902464) : Int) : ℝ) / ((820014970512968070381425928677057221793644687254075061807081 : Int) : ℝ) = -((1481628401765963/1125899906842624 : ℝ) * ((450025785496938641976232771584/905546779858980046487239069741 : ℝ) ^ 2 + (-30622244901602471466407821312/53267457638763532146308180573 : ℝ) ^ 2))
    norm_num
  · change (((-24067990583252521352861492842214363077109528358101496002124908028432384) : Int) : ℝ) / ((24074937850032996546351720640067753750781472663050803703099134283336769 : Int) : ℝ) = (4514944395491881/4503599627370496 : ℝ) * (-154726468781026822503447038879858688/155161006216230102618683277168174113 : ℝ) ∧
      ((40971971387392872097407038350351621693976428459131666552520098294912 : Int) : ℝ) / ((24074937850032996546351720640067753750781472663050803703099134283336769 : Int) : ℝ) = (4514944395491881/4503599627370496 : ℝ) * (-3717902713127391818735733427929088/155161006216230102618683277168174113 : ℝ) * (-10992493256884381494292605366868959/155161006216230102618683277168174113 : ℝ)
    norm_num
  · change ((578326696097725211264347047436394873865089997447980020876867664499584 : Int) : ℝ) / ((24074937850032996546351720640067753750781472663050803703099134283336769 : Int) : ℝ) = -((4514944395491881/4503599627370496 : ℝ) * (-3717902713127391818735733427929088/155161006216230102618683277168174113 : ℝ)) ∧
      ((1705114130443721985087865874844742277671208400054469159816282017165312 : Int) : ℝ) / ((24074937850032996546351720640067753750781472663050803703099134283336769 : Int) : ℝ) = (4514944395491881/4503599627370496 : ℝ) * (-154726468781026822503447038879858688/155161006216230102618683277168174113 : ℝ) * (-10992493256884381494292605366868959/155161006216230102618683277168174113 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((24074937850032996546351720640067753750781472663050803703099134283336769 : Int) : ℝ) = 0 ∧
      (((-24014444394627853519383121313319493152833117969459545658504092862906368) : Int) : ℝ) / ((24074937850032996546351720640067753750781472663050803703099134283336769 : Int) : ℝ) = -((4514944395491881/4503599627370496 : ℝ) * ((-3717902713127391818735733427929088/155161006216230102618683277168174113 : ℝ) ^ 2 + (-154726468781026822503447038879858688/155161006216230102618683277168174113 : ℝ) ^ 2))
    norm_num
  · change (((-1213665520068748270042670198640837510677216408437408716531516288960) : Int) : ℝ) / ((2191058539730615730264058097764180435766499176725580529626253270201 : Int) : ℝ) = (1713698896268795/1125899906842624 : ℝ) * (-538687985660645353826328183308288/1480222462919211252118909127776149 : ℝ) ∧
      ((1375257332402970196752145884311812772884635151236660570134653009280 : Int) : ℝ) / ((2191058539730615730264058097764180435766499176725580529626253270201 : Int) : ℝ) = (1713698896268795/1125899906842624 : ℝ) * (-809680820734517805552411380547584/1480222462919211252118909127776149 : ℝ) * (-1115925966348202562146339036833899/1480222462919211252118909127776149 : ℝ)
    norm_num
  · change ((1824213126233531204342844613104307711963406208719319182081346929280 : Int) : ℝ) / ((2191058539730615730264058097764180435766499176725580529626253270201 : Int) : ℝ) = -((1713698896268795/1125899906842624 : ℝ) * (-809680820734517805552411380547584/1480222462919211252118909127776149 : ℝ)) ∧
      ((914971162939398736807294627942001497067855454604755500789232848960 : Int) : ℝ) / ((2191058539730615730264058097764180435766499176725580529626253270201 : Int) : ℝ) = (1713698896268795/1125899906842624 : ℝ) * (-538687985660645353826328183308288/1480222462919211252118909127776149 : ℝ) * (-1115925966348202562146339036833899/1480222462919211252118909127776149 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((2191058539730615730264058097764180435766499176725580529626253270201 : Int) : ℝ) = 0 ∧
      (((-1439525117942597433197428868951896877133158650873462311343882240000) : Int) : ℝ) / ((2191058539730615730264058097764180435766499176725580529626253270201 : Int) : ℝ) = -((1713698896268795/1125899906842624 : ℝ) * ((-809680820734517805552411380547584/1480222462919211252118909127776149 : ℝ) ^ 2 + (-538687985660645353826328183308288/1480222462919211252118909127776149 : ℝ) ^ 2))
    norm_num
  · change ((140006397582074516405590800804761587546594569290969317742573507584 : Int) : ℝ) / ((306645852055481549360974551093280207977229125278717597124516276361 : Int) : ℝ) = (35717058577061/35184372088832 : ℝ) * (249059695506065043016496885792768/553756130490201931598189818097981 : ℝ) ∧
      ((46941972442605985290067210519197848220773625143358333072450803712 : Int) : ℝ) / ((306645852055481549360974551093280207977229125278717597124516276361 : Int) : ℝ) = (35717058577061/35184372088832 : ℝ) * (-485321188065045032857262855553024/553756130490201931598189818097981 : ℝ) * (-95280976826651521968122223054531/553756130490201931598189818097981 : ℝ)
    norm_num
  · change ((272818414369196067368508505918782986677297898873261422564621658112 : Int) : ℝ) / ((306645852055481549360974551093280207977229125278717597124516276361 : Int) : ℝ) = -((35717058577061/35184372088832 : ℝ) * (-485321188065045032857262855553024/553756130490201931598189818097981 : ℝ)) ∧
      (((-24089929824870149143328562112865448224222013313471016672088566784) : Int) : ℝ) / ((306645852055481549360974551093280207977229125278717597124516276361 : Int) : ℝ) = (35717058577061/35184372088832 : ℝ) * (249059695506065043016496885792768/553756130490201931598189818097981 : ℝ) * (-95280976826651521968122223054531/553756130490201931598189818097981 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((306645852055481549360974551093280207977229125278717597124516276361 : Int) : ℝ) = 0 ∧
      (((-302072516272273171812537055926675468744754677875644021119071027200) : Int) : ℝ) / ((306645852055481549360974551093280207977229125278717597124516276361 : Int) : ℝ) = -((35717058577061/35184372088832 : ℝ) * ((-485321188065045032857262855553024/553756130490201931598189818097981 : ℝ) ^ 2 + (249059695506065043016496885792768/553756130490201931598189818097981 : ℝ) ^ 2))
    norm_num
  · change ((14753790162868618420056872060536196304831194282968345448304881910 : Int) : ℝ) / ((24488032173850615187164649916687019432873806293234777578206112369 : Int) : ℝ) = (6704275224026057/4503599627370496 : ℝ) * (63333661805203651670530106327040/156486523936889259496816749376537 : ℝ) ∧
      ((14478163238250685789143912063044292179052464171794181136274325520 : Int) : ℝ) / ((24488032173850615187164649916687019432873806293234777578206112369 : Int) : ℝ) = (6704275224026057/4503599627370496 : ℝ) * (83898973943555477646403449126912/156486523936889259496816749376537 : ℝ) * (115921704729585918648922246804505/156486523936889259496816749376537 : ℝ)
    norm_num
  · change (((-19544548999083711887050915524320745314484815967901476282680901648) : Int) : ℝ) / ((24488032173850615187164649916687019432873806293234777578206112369 : Int) : ℝ) = -((6704275224026057/4503599627370496 : ℝ) * (83898973943555477646403449126912/156486523936889259496816749376537 : ℝ)) ∧
      ((10929276616765288143002628181147666847186342425515120535545852150 : Int) : ℝ) / ((24488032173850615187164649916687019432873806293234777578206112369 : Int) : ℝ) = (6704275224026057/4503599627370496 : ℝ) * (63333661805203651670530106327040/156486523936889259496816749376537 : ℝ) * (115921704729585918648922246804505/156486523936889259496816749376537 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((24488032173850615187164649916687019432873806293234777578206112369 : Int) : ℝ) = 0 ∧
      (((-16449845641474477098352200467238640172035798785084437866739662848) : Int) : ℝ) / ((24488032173850615187164649916687019432873806293234777578206112369 : Int) : ℝ) = -((6704275224026057/4503599627370496 : ℝ) * ((83898973943555477646403449126912/156486523936889259496816749376537 : ℝ) ^ 2 + (63333661805203651670530106327040/156486523936889259496816749376537 : ℝ) ^ 2))
    norm_num
  · change (((-612138768782001693983515530775151534831369256880631848966713432) : Int) : ℝ) / ((1093441330943375988381879353986953621666364299802485575122855201 : Int) : ℝ) = (610419541280459/562949953421312 : ℝ) * (-17072357725595996023400561639424/33067224421523134368644409733649 : ℝ) ∧
      (((-350301378098366087139843492546640929396201335380622512237258536) : Int) : ℝ) / ((1093441330943375988381879353986953621666364299802485575122855201 : Int) : ℝ) = (610419541280459/562949953421312 : ℝ) * (-25269041190860268656524951289856/33067224421523134368644409733649 : ℝ) * (12784814817871463944697158447633/33067224421523134368644409733649 : ℝ)
    norm_num
  · change ((906035359116451343046846490297823638432804497160665159625549608 : Int) : ℝ) / ((1093441330943375988381879353986953621666364299802485575122855201 : Int) : ℝ) = -((610419541280459/562949953421312 : ℝ) * (-25269041190860268656524951289856/33067224421523134368644409733649 : ℝ)) ∧
      (((-236671838614425992842990440836701662332748258552410986911789144) : Int) : ℝ) / ((1093441330943375988381879353986953621666364299802485575122855201 : Int) : ℝ) = (610419541280459/562949953421312 : ℝ) * (-17072357725595996023400561639424/33067224421523134368644409733649 : ℝ) * (12784814817871463944697158447633/33067224421523134368644409733649 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((1093441330943375988381879353986953621666364299802485575122855201 : Int) : ℝ) = 0 ∧
      (((-1008409306543962109656276888686329714308660643676604836540841984) : Int) : ℝ) / ((1093441330943375988381879353986953621666364299802485575122855201 : Int) : ℝ) = -((610419541280459/562949953421312 : ℝ) * ((-25269041190860268656524951289856/33067224421523134368644409733649 : ℝ) ^ 2 + (-17072357725595996023400561639424/33067224421523134368644409733649 : ℝ) ^ 2))
    norm_num
  · change ((474696635374344733992312647306520849792000226593839802358972180919091200 : Int) : ℝ) / ((474697923635419415830581221077787250706586072875062876412829452397201281 : Int) : ℝ) = (2253209669495225/2251799813685248 : ℝ) * (688550281185090879385878942170742784/688983253523203868466770217054313409 : ℝ) ∧
      (((-39116402759706349698993526069547698413346270190133123297583620902400) : Int) : ℝ) / ((474697923635419415830581221077787250706586072875062876412829452397201281 : Int) : ℝ) = (2253209669495225/2251799813685248 : ℝ) * (-1604149417934146229309064213430272/688983253523203868466770217054313409 : ℝ) * (24369255630745932014866686914141121/688983253523203868466770217054313409 : ℝ)
    norm_num
  · change ((1105924072851197187462031345116425698248731920131012699741482391129600 : Int) : ℝ) / ((474697923635419415830581221077787250706586072875062876412829452397201281 : Int) : ℝ) = -((2253209669495225/2251799813685248 : ℝ) * (-1604149417934146229309064213430272/688983253523203868466770217054313409 : ℝ)) ∧
      ((16789963464769186701690794551423574573399377508728555057698572766412800 : Int) : ℝ) / ((474697923635419415830581221077787250706586072875062876412829452397201281 : Int) : ℝ) = (2253209669495225/2251799813685248 : ℝ) * (688550281185090879385878942170742784/688983253523203868466770217054313409 : ℝ) * (24369255630745932014866686914141121/688983253523203868466770217054313409 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((474697923635419415830581221077787250706586072875062876412829452397201281 : Int) : ℝ) = 0 ∧
      (((-474400900400217683925356956855288011785458973588195235636663002595328000) : Int) : ℝ) / ((474697923635419415830581221077787250706586072875062876412829452397201281 : Int) : ℝ) = -((2253209669495225/2251799813685248 : ℝ) * ((-1604149417934146229309064213430272/688983253523203868466770217054313409 : ℝ) ^ 2 + (688550281185090879385878942170742784/688983253523203868466770217054313409 : ℝ) ^ 2))
    norm_num
  · change ((2446398149227566265699158209925280879021248436098635631029654952 : Int) : ℝ) / ((4550355083273861979855394356606234705599921954349618903272613729 : Int) : ℝ) = (1067554535678069/562949953421312 : ℝ) * (19124241226233154138569810378752/67456319817151765367736614215473 : ℝ) ∧
      (((-3259967165808458133619385615200911757187727175425385086703652000) : Int) : ℝ) / ((4550355083273861979855394356606234705599921954349618903272613729 : Int) : ℝ) = (1067554535678069/562949953421312 : ℝ) * (-29993267104046306376395679334400/67456319817151765367736614215473 : ℝ) * (57315115015325930155762988572465/67456319817151765367736614215473 : ℝ)
    norm_num
  · change ((3836778268200054620482382209514678654417541479044991721422474400 : Int) : ℝ) / ((4550355083273861979855394356606234705599921954349618903272613729 : Int) : ℝ) = -((1067554535678069/562949953421312 : ℝ) * (-29993267104046306376395679334400/67456319817151765367736614215473 : ℝ)) ∧
      ((2078613118479175680711582500275730282970135794408368803391477160 : Int) : ℝ) / ((4550355083273861979855394356606234705599921954349618903272613729 : Int) : ℝ) = (1067554535678069/562949953421312 : ℝ) * (19124241226233154138569810378752/67456319817151765367736614215473 : ℝ) * (57315115015325930155762988572465/67456319817151765367736614215473 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((4550355083273861979855394356606234705599921954349618903272613729 : Int) : ℝ) = 0 ∧
      (((-2399523487156005532328064360841108456133210037938092984078696448) : Int) : ℝ) / ((4550355083273861979855394356606234705599921954349618903272613729 : Int) : ℝ) = -((1067554535678069/562949953421312 : ℝ) * ((-29993267104046306376395679334400/67456319817151765367736614215473 : ℝ) ^ 2 + (19124241226233154138569810378752/67456319817151765367736614215473 : ℝ) ^ 2))
    norm_num
  · change ((14446530112361467796748197709752691000339601727949154860398743704 : Int) : ℝ) / ((44130540530440942747512065095588563017382383596232600430237331623 : Int) : ℝ) = (4568337042784487/4503599627370496 : ℝ) * (179367840896071293439646476795904/555800129284877550065690284445481 : ℝ) ∧
      (((-6995111763711079460501564339876710004983716684893240349241264928) : Int) : ℝ) / ((44130540530440942747512065095588563017382383596232600430237331623 : Int) : ℝ) = (4568337042784487/4503599627370496 : ℝ) * (517733355399121543237574410108928/555800129284877550065690284445481 : ℝ) * (-93236978031975903500621756707031/555800129284877550065690284445481 : ℝ)
    norm_num
  · change (((-41698949329947440002892482935556141395556900077949735919347938528) : Int) : ℝ) / ((44130540530440942747512065095588563017382383596232600430237331623 : Int) : ℝ) = -((4568337042784487/4503599627370496 : ℝ) * (517733355399121543237574410108928/555800129284877550065690284445481 : ℝ)) ∧
      (((-2423444579722541948552665172062210571816516681973604299843628904) : Int) : ℝ) / ((44130540530440942747512065095588563017382383596232600430237331623 : Int) : ℝ) = (4568337042784487/4503599627370496 : ℝ) * (179367840896071293439646476795904/555800129284877550065690284445481 : ℝ) * (-93236978031975903500621756707031/555800129284877550065690284445481 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((44130540530440942747512065095588563017382383596232600430237331623 : Int) : ℝ) = 0 ∧
      (((-43505171362621880864608168366851749448191802661521615879562854400) : Int) : ℝ) / ((44130540530440942747512065095588563017382383596232600430237331623 : Int) : ℝ) = -((4568337042784487/4503599627370496 : ℝ) * ((517733355399121543237574410108928/555800129284877550065690284445481 : ℝ) ^ 2 + (179367840896071293439646476795904/555800129284877550065690284445481 : ℝ) ^ 2))
    norm_num
  · change (((-90507491426875488846289595484332986033469208196361632373204640) : Int) : ℝ) / ((147208754293250680056741880772463872346626276226874569712083261 : Int) : ℝ) = (725490172811345/562949953421312 : ℝ) * (-94936256449017615002696482291712/198995364028623623951471186232453 : ℝ) ∧
      (((-73232996532337851806756686181842123019713186424751155709536480) : Int) : ℝ) / ((147208754293250680056741880772463872346626276226874569712083261 : Int) : ℝ) = (725490172811345/562949953421312 : ℝ) * (121779271559207829846569342992384/198995364028623623951471186232453 : ℝ) * (-125523189629803102831684834343803/198995364028623623951471186232453 : ℝ)
    norm_num
  · change (((-116098283088875661229730404744255545834615266381930377074120480) : Int) : ℝ) / ((147208754293250680056741880772463872346626276226874569712083261 : Int) : ℝ) = -((725490172811345/562949953421312 : ℝ) * (121779271559207829846569342992384/198995364028623623951471186232453 : ℝ)) ∧
      ((57090722011289304398615910027533619057650704363039261466892640 : Int) : ℝ) / ((147208754293250680056741880772463872346626276226874569712083261 : Int) : ℝ) = (725490172811345/562949953421312 : ℝ) * (-94936256449017615002696482291712/198995364028623623951471186232453 : ℝ) * (-125523189629803102831684834343803/198995364028623623951471186232453 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((147208754293250680056741880772463872346626276226874569712083261 : Int) : ℝ) = 0 ∧
      (((-114227820690473349995285757231675606890580866121267524141056000) : Int) : ℝ) / ((147208754293250680056741880772463872346626276226874569712083261 : Int) : ℝ) = -((725490172811345/562949953421312 : ℝ) * ((121779271559207829846569342992384/198995364028623623951471186232453 : ℝ) ^ 2 + (-94936256449017615002696482291712/198995364028623623951471186232453 : ℝ) ^ 2))
    norm_num
  · change ((484399538958820847881477497738248171721423595819323719859157594137600 : Int) : ℝ) / ((490409277472807487216586562541778538826103933159234685955418204532225 : Int) : ℝ) = (4664019170268669/2251799813685248 : ℝ) * (2112145489406680970589510089834496/4429037265468907689744126377334733 : ℝ) ∧
      (((-67028174743452304084060156762354782765965336294572209287122858414464) : Int) : ℝ) / ((490409277472807487216586562541778538826103933159234685955418204532225 : Int) : ℝ) = (4664019170268669/2251799813685248 : ℝ) * (1668697539419825344248017737220096/22145186327344538448720631886673665 : ℝ) * (-19393188540934082579523338747087103/22145186327344538448720631886673665 : ℝ)
    norm_num
  · change (((-15307966668219335071365440430327213246691479463975330377026866379904) : Int) : ℝ) / ((98081855494561497443317312508355707765220786631846937191083640906445 : Int) : ℝ) = -((4664019170268669/2251799813685248 : ℝ) * (1668697539419825344248017737220096/22145186327344538448720631886673665 : ℝ)) ∧
      (((-84840573922562353803576424932074840777074654068676124470890656984064) : Int) : ℝ) / ((98081855494561497443317312508355707765220786631846937191083640906445 : Int) : ℝ) = (4664019170268669/2251799813685248 : ℝ) * (2112145489406680970589510089834496/4429037265468907689744126377334733 : ℝ) * (-19393188540934082579523338747087103/22145186327344538448720631886673665 : ℝ)
    norm_num
  · change ((0 : Int) : ℝ) / ((490409277472807487216586562541778538826103933159234685955418204532225 : Int) : ℝ) = 0 ∧
      (((-236770793456917085982603926079282580469688214806363935409531883880448) : Int) : ℝ) / ((490409277472807487216586562541778538826103933159234685955418204532225 : Int) : ℝ) = -((4664019170268669/2251799813685248 : ℝ) * ((1668697539419825344248017737220096/22145186327344538448720631886673665 : ℝ) ^ 2 + (2112145489406680970589510089834496/4429037265468907689744126377334733 : ℝ) ^ 2))
    norm_num
  -- end generated

theorem matrix_eq (i : Fin 11) (k : Fin 3) (j : Fin 19) :
    T (i,k) j = N11Shell.Bq i 0 j * N11Shell.G1 i k +
      N11Shell.Bq i 1 j * N11Shell.G2 i k := by
  have hd : 0 < ((gg i k).den : ℝ) := by exact_mod_cast Frame33.Source.positive i k
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  change _ = N11Shell.Brow (src i 0) j * _ + N11Shell.Brow (src i 1) j * _
  rw [← (cast_basis i k).1, ← (cast_basis i k).2, ← cast_row, ← cast_row,
    div_mul_div_comm, div_mul_div_comm, ← add_div]
  apply (div_eq_div_iff (positive (i,k)).ne' (mul_pos hs hd).ne').2
  exact_mod_cast agree i k j

theorem tang_eq (u : Fin 19 → ℝ) (i : Fin 11) (k : Fin 3) :
    Frame.push T u (i,k) = N11Shell.tang u i k := by
  simp only [Frame.push, N11Shell.tang, matrix_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end Link

namespace Transfer

theorem angle_exp {x : Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    speed (fun k => t * x k) = speed x * t := by
  simp only [speed, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht, mul_comm]

theorem archive_exp (d : Fin 19 → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin 11) :
    expRow (Link.C i) (fun k => t * N11Shell.tang d i k) = N11Shell.shellChart t d i := by
  rw [Link.chart_center]
  funext k
  rw [expRow, angle_exp ht]
  change Real.cos (N11Shell.al d i * t) * _ +
    Real.sinc (N11Shell.al d i * t) * _ = _
  by_cases h : N11Shell.al d i = 0
  · have hk : N11Shell.tang d i k = 0 := by
      have hv : |N11Shell.tang d i k| ≤ N11Shell.al d i := coord_speed _ _
      rw [h] at hv
      exact abs_nonpos_iff.mp hv
    simp [N11Shell.shellChart, PairDot.rot, h, hk]
  simp only [N11Shell.shellChart, PairDot.rot, N11Shell.ehat, if_neg h]
  rw [← angle_sinc (N11Shell.al d i * t)]
  field_simp
  <;> ring

end Transfer

namespace Registered
open Transfer
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

theorem chartRadius_pos : 0 < h.chartRadius := by
  have H := (abs_le.mp h.table_recovery.2).2
  have hl : 0 < ∑ j, Frame.pull Link.T h.flat j ^ 2 := by linarith only [H]
  apply Real.sqrt_pos.mpr
  simp only [coordinates, mul_pow, ← Finset.mul_sum]
  exact mul_pos (sq_pos_of_pos h.pos) hl

def unitDirection (j : Fin 19) := h.coordinates j / h.chartRadius

theorem unitDirection_unit : ∑ j, h.unitDirection j ^ 2 = 1 := by
  simp only [unitDirection, div_pow, ← Finset.sum_div]
  have hz := pow_ne_zero 2 h.chartRadius_pos.ne'
  have hnorm : h.chartRadius ^ 2 = ∑ j, h.coordinates j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  rw [← hnorm]
  exact div_self hz

theorem chart_displacement (i : Fin 11) (k : Fin 3) :
    h.displacement i k = h.chartRadius * N11Shell.tang h.unitDirection i k := by
  rw [← Link.tang_eq]
  simp only [displacement, Frame.push, unitDirection, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, mul_div_cancel₀ _ h.chartRadius_pos.ne']

theorem projected_eq : h.projected = N11Shell.shellChart h.chartRadius h.unitDirection := by
  funext i
  have heq : h.displacement i =
      fun k => h.chartRadius * N11Shell.tang h.unitDirection i k :=
    funext (h.chart_displacement i)
  rw [projected, heq]
  exact archive_exp h.unitDirection h.chartRadius_pos.le i

theorem projected_unit : OnUnitSphere h.projected := by
  rw [h.projected_eq]
  exact N11Shell.shellChart_unit _ _

theorem archive_price (hcap : ∀ i j, i < j → dot (p i) (p j) ≤ 283449/500000) :
    energy (N11Shell.shellChart h.chartRadius h.unitDirection) ≤ energy p + 165 / 10^12 := by
  rw [← h.projected_eq]
  exact h.price hcap
end Registered

end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Link.matrix_eq
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.archive_price

-- Begin ShellPhysicalShadow.lean

/-! A literal chart parameter at the *same* radius as the registered
angle distance. Prices are attached only to the physical configuration.
In particular the comparison point need not itself be stationary.

The separation bound below allows chord travel of 9e-5 per row, covering
also the intended narrow-band endpoint transfer. This lemma does not
assert an energy comparison to the endpoint of that longer path. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel Transfer
noncomputable section
set_option maxHeartbeats 1800000

def debit (r : ℝ) := 2 * (1/10^15 + 7 * (36/10^14*r))

namespace Registered
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

def shadow : Configuration 11 := N11Shell.shellChart r h.unitDirection

theorem shadow_unit : OnUnitSphere h.shadow :=
  N11Shell.shellChart_unit _ _

theorem chartRadius_relative :
    (99/100) * r ≤ h.chartRadius ∧ |h.chartRadius - r| ≤ 265/10^15 * r := by
  have hsq : h.chartRadius^2 = r^2 * ∑ j, Frame.pull Link.T h.flat j ^ 2 := by
    rw [chartRadius, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp only [coordinates, mul_pow, Finset.mul_sum]
  have he : |h.chartRadius ^ 2 - r ^ 2| ≤ r^2 * (5292 / 10 ^ 16) := by
    rw [hsq, ← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h.table_recovery.2 (sq_nonneg _)
  have hl : (99/100) * r ≤ h.chartRadius := by
    apply le_of_sq_le_sq _ h.chartRadius_pos.le
    linarith only [(abs_le.mp he).1, sq_nonneg r]
  have hf : (9999/10000) * r ≤ h.chartRadius := by
    apply le_of_sq_le_sq _ h.chartRadius_pos.le
    linarith only [(abs_le.mp he).1, sq_nonneg r]
  refine ⟨hl, ?_⟩
  apply le_of_mul_le_mul_right _ (add_pos h.chartRadius_pos h.pos)
  rw [← abs_of_pos (add_pos h.chartRadius_pos h.pos), ← abs_mul,
    show (h.chartRadius - r) * (h.chartRadius + r) = h.chartRadius ^ 2 - r ^ 2 by ring]
  rw [abs_of_pos (add_pos h.chartRadius_pos h.pos)]
  have hd := mul_le_mul_of_nonneg_right hf h.pos.le
  linarith only [he, hd, sq_nonneg r]

theorem u_entry (i : Fin 11) (k : Fin 3) : |h.u i k| ≤ 1 := by
  have h1 : h.u i k ^ 2 ≤ ∑ j, h.u i j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (h.u i j)) (Finset.mem_univ k)
  have h2 : (∑ j, h.u i j ^ 2) ≤ ∑ t, ∑ j, h.u t j ^ 2 :=
    Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun j _ => sq_nonneg (h.u t j))
      (Finset.mem_univ i)
  exact le_of_sq_le_sq (by rw [sq_abs, one_pow]; exact (h1.trans h2).trans_eq h.unit) zero_le_one

theorem shadow_tangent (i : Fin 11) (k : Fin 3) :
    |h.u i k - N11Shell.tang h.unitDirection i k| ≤ 36 / 10 ^ 14 := by
  let t := N11Shell.tang h.unitDirection i k
  have he : |h.chartRadius * (h.u i k - t)| ≤
      (265/10^15 + 882/10^16) * r := by
    have ha : |(h.chartRadius - r) * h.u i k| ≤ 265/10^15 * r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.u_entry i k)).trans
        h.chartRadius_relative.2
    have hb : |r * h.u i k - h.chartRadius * t| ≤ 882/10^16 * r := by
      have eq : h.chartRadius * t = r * Frame.push Link.T (Frame.pull Link.T h.flat) (i,k) := by
        rw [← h.chart_displacement i k]
        simp only [displacement, Frame.push, coordinates, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [eq, ← mul_sub, abs_mul, abs_of_pos h.pos, mul_comm _ r]
      exact mul_le_mul_of_nonneg_left (h.table_recovery.1 (i,k)) h.pos.le
    rw [show h.chartRadius * (h.u i k - t) =
      (h.chartRadius - r) * h.u i k + (r * h.u i k - h.chartRadius * t) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  rw [abs_mul, abs_of_pos h.chartRadius_pos] at he
  apply le_of_mul_le_mul_left _ h.chartRadius_pos
  exact he.trans (by linarith only [h.chartRadius_relative.1, h.pos])

theorem shadow_error (i : Fin 11) :
    chord (h.q i) (h.shadow i) ≤ debit r := by
  rw [← h.inverse_exp i, shadow, ← archive_exp h.unitDirection h.pos.le i]
  have hb (k : Fin 3) : |Link.C i k| ≤ 1 := by
    have hh := Link.radial_le (i,k) i
    simpa only [Link.radial, if_true] using hh
  have ht (k : Fin 3) :
      |r * h.u i k - r * N11Shell.tang h.unitDirection i k| ≤ 36 / 10 ^ 14 * r := by
    rw [← mul_sub, abs_mul, abs_of_pos h.pos, mul_comm _ r]
    exact mul_le_mul_of_nonneg_left (h.shadow_tangent i k) h.pos.le
  have hd : 0 ≤ 36 / 10 ^ 14 * r := mul_nonneg (by norm_num) h.pos.le
  exact chord_le (by linarith only [hd]) (exp_error hd hb (Link.center_error i) ht)

theorem actual_separation (hp : Competitive p) (hc : CapChain.PhysicalPrices comparisonU)
    (i j : Fin 11) (hij : i < j) :
    930885/10^6 ≤ chord (h.q i) (h.q j) := by
  have cap := CapChain.pair_cap_of_stationary hc p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hpair : dot (p (h.σ i)) (p (h.σ j)) < 5667263/10000000 := by
    rcases lt_or_gt_of_ne (h.σ.injective.ne hij.ne) with hl|hg
    · exact cap _ _ hl
    rw [dot_comm]
    exact cap _ _ hg
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sqDistance_nonneg _ _)]
  simp only [q, rotate, Function.comp_apply, sqDistance_lin _ h.orth]
  rw [sqDistance_eq_two_sub_dot (h.sphere _) (h.sphere _)]
  linarith only [hpair]

theorem cap_near (hp : Competitive p) (hc : CapChain.PhysicalPrices comparisonU)
    {w : Configuration 11} (hw : OnUnitSphere w)
    (ht : ∀ i, chord (h.q i) (w i) ≤ 9/10^5) (i j : Fin 11) (hij : i < j) :
    dot (w i) (w j) ≤ 283449/500000 := by
  have hj : chord (w j) (h.q j) ≤ 9/10^5 := by
    unfold chord
    rw [sqDistance_comm]
    exact ht j
  have hlow : 930705/10^6 ≤ chord (w i) (w j) := by
    linarith only [h.actual_separation hp hc i j hij, ht i, hj,
      chord_triangle (h.q i) (w i) (h.q j), chord_triangle (w i) (w j) (h.q j)]
  have ha := pow_le_pow_left₀ (by norm_num) hlow 2
  rw [chord_sq, sqDistance_eq_two_sub_dot (hw i) (hw j)] at ha
  linarith only [ha]

theorem shadow_cap (hp : Competitive p) (hc : CapChain.PhysicalPrices comparisonU)
    (i j : Fin 11) (hij : i < j) :
    dot (h.shadow i) (h.shadow j) ≤ 283449/500000 :=
  h.cap_near hp hc h.shadow_unit
    (fun t => (h.shadow_error t).trans (by unfold debit; linarith only [h.upper])) i j hij

theorem shadow_price (hp : Competitive p) (hc : CapChain.PhysicalPrices comparisonU) :
    energy h.shadow ≤ energy p + 165 * debit r := by
  have hd (i j : Fin 11) (hij : i < j) : 92/100 ≤ chord (h.q i) (h.q j) :=
    le_trans (by norm_num) (h.actual_separation hp hc i j hij)
  have he := energy_price (ε := debit r) (by unfold debit; linarith only [h.pos])
    (by unfold debit; linarith only [h.upper]) h.shadow_error hd
  rw [h.energy_eq] at he
  exact he

end Registered

/-- Early annulus reduction using the two actual chart bounds in
EarlyRootActual. Endpoint continuity and equality of the two energies
are not required. The chart direction and radius are shared. -/
theorem early_of_chart (hc : CapChain.PhysicalPrices comparisonU)
    (small : ∀ (d : Fin 19 → ℝ) (r : ℝ), (∑ j, d j ^ 2) = (1 : ℝ) → 1/10^4 ≤ r → r ≤ 1/20 →
      comparisonU + r^2 / 100 ≤ energy (N11Shell.shellChart r d))
    (large : ∀ (d : Fin 19 → ℝ) (r : ℝ), (∑ j, d j ^ 2) = (1 : ℝ) → 1/20 ≤ r → r ≤ 11/50 →
      comparisonU + r^2 / 5000 ≤ energy (N11Shell.shellChart r d)) :
    RootCover.Band (1 / 10 ^ 4) (11 / 50) := by
  intro p hp hl hu
  obtain ⟨r,hr,hb,⟨h⟩⟩ := registration_interval hp.1 (by norm_num) (by norm_num) hl hu (by norm_num)
  have he := h.shadow_price hp hc
  change energy (N11Shell.shellChart r h.unitDirection) ≤ _ at he
  unfold debit at he
  rcases le_total r (1/20) with hs|hs
  · have hh := small _ _ h.unitDirection_unit hr hs
    have hsq := pow_le_pow_left₀ (by norm_num) hr 2
    linarith only [he,hh,hs,hsq]
  · have hh := large _ _ h.unitDirection_unit hs hb
    have hsq := pow_le_pow_left₀ (by norm_num) hs 2
    linarith only [he,hh,hb,hsq]

end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.cap_near
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.shadow_price
#print axioms Thomson.DelaunayHandoff.ShellPhysical.early_of_chart

-- Begin ShellPhysicalNorm.lean

/- The row-sum error from the integer table controls every chart ray
at once. No postulate of orthogonality of the numerical frame. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2400000
namespace Link
open Frame33.Norm

theorem sum_cast {n : ℕ} (f : Fin n → Int) :
    ((total f : Int) : ℝ) = ∑ i, (f i : ℝ) := by
  unfold total
  rw [← Fin.sum_univ_def, Int.cast_sum]

theorem int_bracket (n d : Int) (hd : 0 < d) :
    (((n/d : Int) : ℝ) ≤ (n : ℝ) / d) ∧
      ((n : ℝ) / d ≤ ((n/d : Int) : ℝ) + 1) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h, div_le_iff₀ h]
  exact ⟨by exact_mod_cast Int.ediv_mul_le n hd.ne',
    by exact_mod_cast (Int.lt_ediv_add_one_mul_self n hd).le⟩

theorem product_bracket (i : Fin 11) (a : Fin 3) (j k : Fin 19) :
    ((piece (row (i,a)) j k : ℝ) ≤ (grid:ℝ) * (T (i,a) j * T (i,a) k)) ∧
    ((grid:ℝ) * (T (i,a) j * T (i,a) k) ≤ (piece (row (i,a)) j k : ℝ) + 1) := by
  have hd : 0 < (row (i,a)).d := (Frame33.atRow_valid i a).1
  have h := int_bracket (grid * val (row (i,a)) j * val (row (i,a)) k)
    _ (mul_pos hd hd)
  have he : (((grid * val (row (i,a)) j * val (row (i,a)) k : Int) : ℝ) /
      (((row (i,a)).d * (row (i,a)).d : Int) : ℝ)) =
      (grid : ℝ) * (T (i,a) j * T (i,a) k) := by
    simp only [T,val,Int.cast_mul]
    ring
  rw [he] at h
  exact h

def basisDot (j k : Fin 19) := ∑ t, T t j * T t k

theorem fit_bracket (j k : Fin 19) :
    (fit j k : ℝ) ≤ (grid : ℝ) * basisDot j k ∧
    (grid : ℝ) * basisDot j k ≤ (fit j k : ℝ) + 33 := by
  unfold fit basisDot
  rw [Fintype.sum_prod_type]
  simp only [sum_cast, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => (product_bracket i a j k).1
  calc
    _ ≤ ∑ i : Fin 11, ∑ a : Fin 3, ((piece (Frame33.atRow i a) j k : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => (product_bracket i a j k).2
    _ = _ := by simp only [Finset.sum_add_distrib]; norm_num

def gramDef (j k : Fin 19) := basisDot j k - if j = k then 1 else 0

theorem gram_error (j k : Fin 19) :
    |gramDef j k| * (grid : ℝ) ≤ cost j k := by
  have hl : -((loss j k : Int) : ℝ) ≤ ((cost j k : Int) : ℝ) := by
    exact_mod_cast (le_max_left (-(loss j k)) (loss j k + 33))
  have hh : ((loss j k : Int) : ℝ) + 33 ≤ ((cost j k : Int) : ℝ) := by
    exact_mod_cast (le_max_right (-(loss j k)) (loss j k + 33))
  have hv : (0:ℝ) < grid := by norm_num [grid]
  rw [← abs_of_pos hv, ← abs_mul, abs_le]
  obtain ⟨h1,h2⟩ := fit_bracket j k
  unfold loss at hl hh
  unfold gramDef
  by_cases hk : j = k
  · rw [if_pos hk]
    simp only [if_pos hk, Int.cast_sub] at hl hh
    constructor <;> linarith only [hl,hh,h1,h2]
  · rw [if_neg hk]
    simp only [if_neg hk, sub_zero] at hl hh
    constructor <;> linarith only [hl,hh,h1,h2]

theorem row_error (j : Fin 19) :
    (∑ k, |gramDef j k|) ≤ 74/10^15 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => gram_error j k)
  rw [← Finset.sum_mul, ← sum_cast] at h
  have h' : ((costRow j : Int) : ℝ) ≤ 73796064 := by exact_mod_cast bound j
  unfold costRow at h'
  norm_num [grid] at h
  linarith only [h,h']

theorem symmetric (j k : Fin 19) : gramDef j k = gramDef k j := by
  simp only [gramDef,basisDot,mul_comm,eq_comm]

theorem quadratic_bound (u : Fin 19 → ℝ) :
    (∑ j, ∑ k, gramDef j k * (u j * u k)) ≤ (74/10^15) * ∑ j, u j ^ 2 := by
  let a (j k : Fin 19) := |gramDef j k| * u j ^ 2
  have hh (j k : Fin 19) :
      gramDef j k * (u j * u k) ≤ (a j k + a k j)/2 := by
    unfold a
    rw [symmetric k j]
    rcases le_total 0 (gramDef j k) with hp|hn
    · rw [abs_of_nonneg hp]
      linarith only [mul_nonneg hp (sq_nonneg (u j - u k))]
    rw [abs_of_nonpos hn]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (u j + u k))]
  calc
    _ ≤ ∑ j, ∑ k, (a j k + a k j)/2 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hh j k
    _ = ∑ j, ∑ k, a j k := by
      have ha : (∑ j, ∑ k, a k j) = ∑ j, ∑ k, a j k := Finset.sum_comm
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ha]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold a
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (row_error j) (sq_nonneg _)

theorem frame_bound (u : Fin 19 → ℝ) :
    (∑ i, ∑ k, N11Shell.tang u i k ^ 2) ≤
      (1 + 74/10^15) * ∑ j, u j ^ 2 := by
  have hsq (t : Site) : Frame.push T u t ^ 2 =
      ∑ j, ∑ k, T t j * T t k * (u j * u k) := by
    rw [sq]
    unfold Frame.push
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have he : (∑ i, ∑ k, N11Shell.tang u i k ^ 2) =
      (∑ j, ∑ k, gramDef j k * (u j * u k)) + ∑ j, u j ^ 2 := by
    calc
      _ = ∑ t : Site, Frame.push T u t ^ 2 := by rw [Fintype.sum_prod_type]; simp_rw [tang_eq]
      _ = ∑ j, ∑ k, basisDot j k * (u j * u k) := by
        simp_rw [hsq]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        simp only [basisDot,Finset.sum_mul]
      _ = _ := by
        simp only [gramDef, sub_mul, Finset.sum_sub_distrib]
        simp [pow_two]
  rw [he]
  linarith only [quadratic_bound u]

end Link
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Link.frame_bound

-- Begin ShellPhysicalContraction.lean

/-! Nonexpansion of the product exponential. This is used to turn a
nearby-copy halfspace into an exclusion at the original nearest pose.
The argument also works on the polar axis and for coincident directions. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2000000
namespace Metric

theorem sin_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    Real.sin b / b ≤ Real.sin a / a := by
  have hp := ha.trans_le hab
  have hh := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show b ∈ Set.Icc (0:ℝ) Real.pi from ⟨hp.le,hb⟩)
    (sub_nonneg.mpr ((div_le_one hp).mpr hab)) (div_nonneg ha.le hp.le)
    (sub_add_cancel 1 (a/b))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, div_mul_cancel₀ a hp.ne'] at hh
  rw [div_le_div_iff₀ hp ha]
  have hx := mul_le_mul_of_nonneg_right hh hp.le
  rw [mul_right_comm, div_mul_cancel₀ _ hp.ne', mul_comm a] at hx
  exact hx

theorem cos_sqrt_convex :
    ConvexOn ℝ (Set.Icc (0:ℝ) (Real.pi^2)) (fun x => Real.cos (Real.sqrt x)) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun z => Real.cos (Real.sqrt z))
      (-(Real.sin (Real.sqrt x) / Real.sqrt x) / 2) x := by
    convert (Real.hasDerivAt_cos (Real.sqrt x)).comp x (Real.hasDerivAt_sqrt hx.ne') using 1
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact (Real.continuous_cos.comp Real.continuous_sqrt).continuousOn
  · rw [interior_Icc]
    exact fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(hd a ha.1).deriv, (hd b hb.1).deriv]
  have hh := sin_ratio (Real.sqrt_pos.mpr ha.1) (Real.sqrt_le_sqrt hab)
    (by simpa only [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_le_sqrt hb.2.le)
  linarith only [hh]

theorem cos_interp {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hπ : a+b ≤ Real.pi) (ht : |t| ≤ 1) :
    Real.arccos (Real.cos a * Real.cos b + t * (Real.sin a * Real.sin b)) ^ 2 ≤
      a^2 + b^2 - 2*a*b*t := by
  let u := (1+t)/2
  let v := (1-t)/2
  have hu : 0 ≤ u := by unfold u; linarith only [(abs_le.mp ht).1]
  have hv : 0 ≤ v := by unfold v; linarith only [(abs_le.mp ht).2]
  have hs : u+v = 1 := by unfold u v; ring
  have hh := pow_le_pow_left₀ (add_nonneg ha hb) hπ 2
  have hm : (a-b)^2 ≤ Real.pi^2 := by linarith only [hh, mul_nonneg ha hb]
  have hi := cos_sqrt_convex.2 ⟨sq_nonneg (a-b),hm⟩ ⟨sq_nonneg (a+b),hh⟩ hu hv hs
  have ht' := (convex_Icc (0:ℝ) (Real.pi^2)) (show (a-b)^2 ∈ _ from ⟨sq_nonneg _,hm⟩)
    (show (a+b)^2 ∈ _ from ⟨sq_nonneg _,hh⟩) hu hv hs
  simp only [smul_eq_mul] at hi ht'
  rw [Real.sqrt_sq_eq_abs, Real.cos_abs, Real.sqrt_sq (add_nonneg ha hb),
    Real.cos_sub, Real.cos_add] at hi
  rw [show u*(Real.cos a * Real.cos b + Real.sin a * Real.sin b) +
      v*(Real.cos a * Real.cos b - Real.sin a * Real.sin b) =
      Real.cos a * Real.cos b + t * (Real.sin a * Real.sin b) by unfold u v; ring] at hi
  have h := Real.antitone_arccos hi
  rw [Real.arccos_cos (Real.sqrt_nonneg _) (by
    simpa only [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_le_sqrt ht'.2)] at h
  have hz := pow_le_pow_left₀ (Real.arccos_nonneg _) h 2
  rw [Real.sq_sqrt ht'.1] at hz
  exact hz.trans_eq (by unfold u v; ring)

theorem rot_contract {a b : ℝ} {c e f : Fin 3 → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hπ : a+b ≤ Real.pi) (hc : (∑ k, c k ^ 2) = 1)
    (he : (∑ k, e k ^ 2) = 1) (hf : (∑ k, f k ^ 2) = 1)
    (hec : dot c e = 0) (hfc : dot c f = 0) :
    Real.arccos (dot (PairDot.rot c e a) (PairDot.rot c f b)) ^ 2 ≤
       ∑ k, (a * e k - b * f k)^2 := by
  have hcc : dot c c = 1 := by simpa only [dot, pow_two] using hc
  have hec' := (dot_comm e c).trans hec
  have eq := PairDot.dot_rot c e c f a b 1
  simp only [PairDot.Fgen, hcc, hec', hfc, mul_one, one_mul, zero_mul, add_zero] at eq
  rw [eq]
  refine (cos_interp ha hb hπ (PairDot.abs_dot_le_one he hf)).trans_eq ?_
  have heq (k : Fin 3) :
      (a * e k - b * f k)^2 = a^2 * e k^2 + b^2 * f k^2 - 2*a*b*(e k*f k) := by ring
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, he, hf]
  simp only [dot, mul_one]

theorem tangent_identity (d : Fin 19 → ℝ) (i : Fin 11) (k : Fin 3) :
    N11Shell.al d i * N11Shell.ehat d i k = N11Shell.tang d i k := by
  by_cases h : N11Shell.al d i = 0
  · have hv : N11Shell.tang d i k ^ 2 ≤ N11Shell.al d i ^ 2 := by
      unfold N11Shell.al
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (N11Shell.tang d i j)) (Finset.mem_univ k)
    rw [h] at hv
    rw [h, zero_mul]
    exact (sq_eq_zero_iff.mp (le_antisymm (by simpa using hv) (sq_nonneg _))).symm
  simp only [N11Shell.ehat, if_neg h, mul_div_cancel₀ _ h]

theorem shell_contraction (u v : Fin 19 → ℝ) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (i : Fin 11) (hπ : N11Shell.al u i * r + N11Shell.al v i * s ≤ Real.pi) :
    Real.arccos (dot (N11Shell.shellChart r u i) (N11Shell.shellChart s v i))^2 ≤
      ∑ k, (r * N11Shell.tang u i k - s * N11Shell.tang v i k)^2 := by
  have h := rot_contract (mul_nonneg (N11Shell.al_nonneg u i) hr)
    (mul_nonneg (N11Shell.al_nonneg v i) hs) hπ (N11Shell.P_unit i)
    (N11Shell.ehat_unit u i) (N11Shell.ehat_unit v i)
    (N11Shell.ehat_perp u i) (N11Shell.ehat_perp v i)
  refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [mul_comm (N11Shell.al u i) r, mul_assoc, tangent_identity,
    mul_comm (N11Shell.al v i) s, mul_assoc, tangent_identity]

end Metric
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Metric.shell_contraction

-- Begin ShellPhysicalOsc.lean

/-! One coordinate of a great-circle rotation. Using a zero-speed second
frame makes this an instance of the common 2-site Taylor theorem. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Osc
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 9000

def poly (q c d : ℝ) :=
  c + d - q * (c/2 + d/6) + q^2 * (c/24 + d/120) -
    q^3 * (c/720 + d/5040) + q^4 * (c/40320 + d/362880) - q^5 * (c/3628800 + d/39916800) +
    q^6 * (c/479001600 + d/6227020800)

theorem poly_eq (q c d : ℝ) :
    PairDot.T (fun n => (PairDot.coef q 0 c d 0 0 n).1) 14 1 = poly q c d := by
  norm_num [PairDot.T, Finset.sum_range_succ, PairDot.coef, Nat.factorial, poly]
  <;> ring

def axis (k j : Fin 3) : ℝ := if j = k then 1 else 0

theorem axis_unit (k : Fin 3) : ∑ j, axis k j ^ 2 = 1 := by simp [axis]

theorem axis_dot (x : Fin 3 → ℝ) (k : Fin 3) : dot x (axis k) = x k := by
  simp [dot,axis]

theorem coordinate {x e : Fin 3 → ℝ} (hx : ∑ k, x k ^ 2 = 1)
    (he : ∑ k, e k ^ 2 = 1) (hxe : dot x e = 0) (k : Fin 3)
    {a : ℝ} (ha : 0 ≤ a) :
    |PairDot.rot x e a k - poly (a^2) (x k) (a * e k)| ≤ a^14 / 87178291200 := by
  let j : Fin 3 := if k=0 then 1 else 0
  have hj : j ≠ k := by unfold j; split <;> omega
  have hkj : dot (axis k) (axis j) = 0 := by rw [axis_dot]; exact if_neg hj
  have h := PairDot.pair_dot_taylor hx he hxe (axis_unit k) (axis_unit j) hkj
    ha (le_refl (0:ℝ)) 14 (le_of_lt zero_lt_one)
  have h0 : PairDot.rot (axis k) (axis j) 0 = axis k := by funext l; simp [PairDot.rot]
  simp only [mul_one,add_zero,zero_mul,mul_zero,h0,axis_dot,zero_pow (by decide : 2 ≠ 0),poly_eq] at h
  norm_num [Nat.factorial] at h
  exact h

theorem site (v : Fin 19 → ℝ) (i : Fin 11) (k : Fin 3)
    (h : N11Shell.al v i ^ 2 ≤ 26/100) :
    |N11Shell.shellChart 1 v i k -
      poly (N11Shell.al v i ^ 2) (N11Shell.P i k) (N11Shell.tang v i k)| ≤ 1 / 10 ^ 15 := by
  have hp := coordinate (N11Shell.P_unit i) (N11Shell.ehat_unit v i)
    (N11Shell.ehat_perp v i) k (N11Shell.al_nonneg v i)
  rw [Metric.tangent_identity] at hp
  simp only [N11Shell.shellChart, mul_one]
  refine hp.trans ?_
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 7
  rw [← pow_mul] at hh
  linarith only [hh]

end
end Thomson.DelaunayHandoff.ShellPhysical.Osc
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Osc.site

-- Begin BridgeBand.lean

namespace Thomson.BridgeMove
open N11ArchiveKernel Thomson.DelaunayHandoff
noncomputable section

/-- Required nonstationary endpoint exclusion. In particular the nominal
1e-8 shell statement alone is insufficient. -/
def Endpoint : Prop :=
  ∀ y : X, OnUnitSphere y → Cap y (5668513/10000000) →
    sInf (orbitAngleSquares y) = (14630727/20000000:ℝ)^2 →
    energy y ≤ comparisonU + 1/1000000 → False

theorem narrow (prices : CapChain.PhysicalPrices comparisonU) (stop : Endpoint) :
    RootCover.Band (14630727/20000000) (1170599/1600000) := by
  intro p hc hl hu
  obtain ⟨y,hy,ha,hd⟩ := ShellPhysical.bridge_arc hc.1 hl hu
  obtain ⟨hyc,hye⟩ := bridge_chord hc hy (cap_of_prices prices hc) hd
  exact (stop y hy hyc ha hye).elim

end
end Thomson.BridgeMove
#print axioms Thomson.BridgeMove.narrow

-- Begin ShellPhysicalPrice.lean

/-! Return any test point to the original physical frame before charging
the second-order movement. Only the original configuration is stationary.
Use the same radius on the physical and chart sides. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel BridgeMove
noncomputable section
set_option maxHeartbeats 1800000

namespace Registered
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

def undo (x : Configuration 11) : Configuration 11 :=
  rotate (fun i j => h.B j i) (x ∘ h.σ.symm)

theorem undo_unit {x : Configuration 11} (hx : OnUnitSphere x) : OnUnitSphere (h.undo x) :=
  onUnitSphere_rotate _ (rows_to_cols _ h.orth) _ (fun i => hx (h.σ.symm i))

theorem undo_pose (x : Configuration 11) : rotate h.B (h.undo x ∘ h.σ) = x := by
  funext i
  simp only [undo, rotate, Function.comp_apply, Equiv.symm_apply_apply,
    Metric.inverse_frame h.orth]

theorem undo_energy (x : Configuration 11) : energy (h.undo x) = energy x := by
  rw [undo, energy_rotate _ (rows_to_cols _ h.orth), energy_reindex]

theorem undo_move (x : Configuration 11) : move p (h.undo x) = move h.q x := by
  have he (i : Fin 11) : D p (h.undo x) (h.σ i) = D h.q x i := by
    have heq : lin h.B (h.undo x (h.σ i)) = x i := congrFun (h.undo_pose x) i
    unfold D
    rw [← sqDistance_lin _ h.orth, heq]
    rfl
  unfold move
  rw [← Equiv.sum_comp h.σ (D p (h.undo x))]
  simp only [he]

theorem shadow_move : move p (h.undo h.shadow) ≤ 16 / 10^23 := by
  rw [h.undo_move]
  have hh (i : Fin 11) : D h.q h.shadow i ≤ (374/10^14 : ℝ)^2 := by
    have ht : Transfer.chord (h.q i) (h.shadow i) ≤ 374/10^14 :=
      (h.shadow_error i).trans (by unfold debit; linarith only [h.upper])
    exact (Transfer.chord_sq _ _).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans (by norm_num)

theorem cap_pose {a : ℝ} (hp : Cap p a) : Cap h.q a := by
  intro i j hij
  have hd : dot (h.q i) (h.q j) = dot (p (h.σ i)) (p (h.σ j)) := by
    simp only [q,rotate,Function.comp_apply,dot,N11Shell.dot_lin _ h.orth]
  rw [hd]
  exact hp _ _ (h.σ.injective.ne hij)

theorem shadow_cap_general {a : ℝ} (hp : Cap p a) :
    Cap h.shadow (a + 2/10^11) := by
  have hd := h.shadow_move
  rw [h.undo_move] at hd
  exact cap_move h.q_unit h.shadow_unit (h.cap_pose hp) (by norm_num) (by linarith only [hd])

theorem shadow_energy_general (hp : Cap p (283449/500000)) :
    energy h.shadow ≤ energy p + 1/10^9 := by
  have hd (i j : Fin 11) (hij : i < j) : 92/100 ≤ Transfer.chord (h.q i) (h.q j) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (sqDistance_nonneg _ _), sqDistance_eq_two_sub_dot (h.q_unit i) (h.q_unit j)]
    linarith only [h.cap_pose hp i j hij.ne]
  have he := Transfer.energy_price (ε := debit r) (by unfold debit; linarith only [h.pos])
    (by unfold debit; linarith only [h.upper]) h.shadow_error hd
  rw [h.energy_eq] at he
  unfold debit at he
  linarith only [he,h.upper]

theorem shadow_price_quadratic (hp : Competitive p)
    (hc : CapChain.PhysicalPrices comparisonU) :
    energy h.shadow ≤ energy p + 16 / 10^21 := by
  have cx := cap_of_prices hc hp
  have hu := h.undo_unit h.shadow_unit
  have cy : Cap (h.undo h.shadow) (5668513/10000000) :=
    (bridge_chord hp hu cx (h.shadow_move.trans (by norm_num))).1
  have hv := stationary_transfer hp.1 hu hp.2.2.1 (cap_mono cx (by norm_num))
    (cap_mono cy (by norm_num))
  rw [h.undo_energy] at hv
  linarith only [hv,h.shadow_move]

end Registered

/-- The endpoint is not stationary. A 1e-9 first-order allowance absorbs
the chart movement after the 1e-6 allowance for geodesic contraction. -/
theorem endpoint_of_shadow
    (out : ∀ (p : Configuration 11) (h : Registered p (14630727/20000000)),
      Cap h.shadow (283449/500000) → energy h.shadow ≤ comparisonU + 1001/10^9 → False) :
    BridgeMove.Endpoint := by
  intro y hy capy hr he
  obtain ⟨h⟩ := registration hy (by norm_num) (by norm_num) hr
  apply out y h (cap_mono (h.shadow_cap_general capy) (by norm_num))
  linarith only [he, h.shadow_energy_general (cap_mono capy (by norm_num))]

/-- A shadow remains competitive to within an explicit additive allowance.
The angle direction and radius are the physical witness, so a price on this
set suffices even when the archived ordinary margin is very small. -/
theorem physical_price {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 37/50)
    (hc : CapChain.PhysicalPrices comparisonU)
    (price : ∀ (p : Configuration 11) (r : ℝ) (h : Registered p r),
      Competitive p → a ≤ r → r ≤ b → Cap h.shadow (283449/500000) →
      energy h.shadow ≤ comparisonU + 16 / 10^21 →
      comparisonU + 16 / 10^21 ≤ energy h.shadow) :
    RootCover.Band a b := by
  intro p hp hl hu
  obtain ⟨r,hr,hb',⟨h⟩⟩ := registration_interval hp.1 ha hb hl hu (ha.le.trans hab)
  have hs : Cap h.shadow (283449/500000) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hi|hi
    · exact h.shadow_cap hp hc i j hi
    rw [dot_comm]
    exact h.shadow_cap hp hc j i hi
  have he := h.shadow_price_quadratic hp hc
  have hv := price p r h hp hr hb' hs (by linarith only [he,hp.2.2.2])
  linarith only [he,hv]
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.shadow_price_quadratic
#print axioms Thomson.DelaunayHandoff.ShellPhysical.physical_price

#print axioms Thomson.DelaunayHandoff.ShellPhysical.endpoint_of_shadow

-- Begin ShellPhysicalNearest.lean

/-! The nearest-copy test for a fixed angular window. The test is at
the **same** registered radial parameter (no regridding). It includes the
physical error on the reference shadow. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 1800000

namespace Metric

def copy (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ) : Configuration 11 :=
  rotate B (corrected ∘ σ)

theorem copy_unit (σ : Equiv.Perm (Fin 11)) {B : Fin 3 → Fin 3 → ℝ}
    (hB : ColumnsOrthonormal B) : OnUnitSphere (copy σ B) :=
  onUnitSphere_rotate B hB _ (fun i => corrected_unit (σ i))

end Metric

namespace Registered
open Metric
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

theorem nearest_bound (σ : Equiv.Perm (Fin 11)) {B : Fin 3 → Fin 3 → ℝ}
    (hB : ColumnsOrthonormal B) :
    r ≤ distance h.q (copy σ B) := by
  let A := RootCover.back B h.B
  have hA : ColumnsOrthonormal A := RootCover.back_orth _ _ hB h.orth
  let τ := σ.symm.trans h.σ
  apply le_of_sq_le_sq _ (distance_nonneg _ _)
  refine h.radius.ge.trans ((inf_le_pose p τ A hA).trans_eq ?_)
  rw [distance_sq, ← Equiv.sum_comp σ.symm
    (fun i => Real.arccos (dot (h.q i) (copy σ B i)) ^ 2)]
  unfold angleSqAtPose
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : lin B (lin A (p (τ i))) = h.q (σ.symm i) :=
    RootCover.lin_back _ _ hB _
  simp only [copy,rotate,Function.comp_apply, Equiv.apply_symm_apply, ← he, dot]
  rw [N11Shell.dot_lin _ hB]

theorem shadow_distance : distance h.q h.shadow ≤ 8 * debit r := by
  have hd : 0 ≤ debit r := by unfold debit; linarith only [h.pos]
  apply le_of_sq_le_sq _ (by positivity)
  rw [distance_sq]
  calc
    _ ≤ ∑ _i : Fin 11, 4 * (debit r)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (RootCover.angle_square_bound (h.q_unit i) (h.shadow_unit i)).trans
      have ht := pow_le_pow_left₀ (show 0 ≤ Transfer.chord (h.q i) (h.shadow i) from Real.sqrt_nonneg _) (h.shadow_error i) 2
      rw [Transfer.chord_sq] at ht
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith only [sq_nonneg (debit r)]

/-- If a point is reached by any common chart tangent at angle R
from a fixed center, retain the original nearest-pose slack. -/
theorem closer_copy_impossible (σ : Equiv.Perm (Fin 11)) {B : Fin 3 → Fin 3 → ℝ}
    (hB : ColumnsOrthonormal B) (z : Configuration 11) (hz : OnUnitSphere z)
    {a b : ℝ} (hz' : distance z (copy σ B) ≤ a) (hb : distance h.shadow z ≤ b)
    (margin : 8*debit r + b + a < r) : False := by
  have ht := (h.nearest_bound σ hB).trans (triangle h.q_unit hz (copy_unit σ hB))
  have ht' := triangle h.q_unit h.shadow_unit hz
  linarith only [ht,ht',h.shadow_distance,hz',hb,margin]

theorem copy_cut (σ : Equiv.Perm (Fin 11)) {B : Fin 3 → Fin 3 → ℝ}
    (hB : ColumnsOrthonormal B) (v : Fin 19 → ℝ)
    (hπ : ∀ i, N11Shell.al h.unitDirection i * r + N11Shell.al v i * 1 ≤ Real.pi)
    {a b W : ℝ} (pose : distance (N11Shell.shellChart 1 v) (copy σ B) ≤ a)
    (hb : 0 ≤ b)
    (hcut : W < (∑ j, v j * h.unitDirection j) →
      ∑ i, ∑ k, (r * N11Shell.tang h.unitDirection i k - N11Shell.tang v i k)^2 ≤ b^2)
    (margin : 8*debit r + b + a < r) : (∑ j, v j * h.unitDirection j) ≤ W := by
  by_contra! hh
  apply h.closer_copy_impossible σ hB _ (N11Shell.shellChart_unit 1 v) pose _ margin
  apply le_of_sq_le_sq _ hb
  rw [distance_sq]
  apply le_trans _ (hcut hh)
  apply Finset.sum_le_sum
  intro i _
  simpa only [one_mul,shadow] using
    shell_contraction h.unitDirection v r 1 h.pos.le zero_le_one i (hπ i)
end Registered

end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.copy_cut

-- Begin ShellPhysicalCopy.lean

/-! Scalar, endpoint-only exclusion test for one copy window in the literal
chart. A pose must be priced in that same chart. Different native rotation
arrays cannot be silently substituted. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel Metric
noncomputable section
set_option maxHeartbeats 1700000

def scaleUp : ℝ := 1 + 74/10^15
def lengthSq (x : Fin 19 → ℝ) := ∑ j, x j ^ 2
def costAt (r n W : ℝ) := scaleUp * (r^2 + n - 2*r*W)

theorem endpoint_max {l r t n W b : ℝ}
    (hl : l ≤ r) (ht : r ≤ t)
    (hlb : costAt l n W ≤ b) (htb : costAt t n W ≤ b) :
    costAt r n W ≤ b := by
  have hpos : 0 < scaleUp := by norm_num [scaleUp]
  rcases le_total (r+l) (2*W) with h|h
  · apply le_trans _ hlb
    unfold costAt
    exact mul_le_mul_of_nonneg_left (by
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]) hpos.le
  apply le_trans _ htb
  unfold costAt
  exact mul_le_mul_of_nonneg_left (by
    have he : 2*W ≤ t+r := by linarith only [h,ht,hl]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he)]) hpos.le

theorem distance_linear {d : Fin 19 → ℝ} (hd : lengthSq d = 1)
    {W : ℝ} (r : ℝ) (hr : 0 ≤ r) (v : Fin 19 → ℝ) (hcut : W ≤ ∑ j, v j * d j) :
    (∑ i, ∑ k, (r * N11Shell.tang d i k - N11Shell.tang v i k)^2) ≤
      costAt r (lengthSq v) W := by
  let u (j : Fin 19) := r*d j - v j
  have h (i : Fin 11) (k : Fin 3) :
      N11Shell.tang u i k = r * N11Shell.tang d i k - N11Shell.tang v i k := by
    simp only [← Link.tang_eq,Frame.push,u,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hu : lengthSq u = r^2 + lengthSq v - 2*r * ∑ j, v j * d j := by
    have heq (j : Fin 19) : u j ^ 2 = r^2*d j^2 + v j^2 - 2*r*(v j*d j) := by
      unfold u
      ring
    unfold lengthSq at hd ⊢
    simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hd,mul_one]
  have hh : (∑ i, ∑ k, N11Shell.tang u i k ^ 2) ≤ scaleUp * lengthSq u := Link.frame_bound u
  simp_rw [h,hu] at hh
  apply hh.trans
  unfold costAt
  apply mul_le_mul_of_nonneg_left _ (by norm_num [scaleUp])
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hcut (by positivity)) _

theorem angular_row_bound {d : Fin 19 → ℝ} (hd : lengthSq d ≤ 2) (i : Fin 11) :
    N11Shell.al d i ≤ 3/2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [N11Shell.al,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have he := Link.frame_bound d
  unfold lengthSq at hd
  refine (Finset.single_le_sum (fun t _ =>
    Finset.sum_nonneg (fun k _ => sq_nonneg (N11Shell.tang d t k))) (Finset.mem_univ i)).trans ?_
  linarith only [hd, he]

/-- The only chart-specific inputs needed for a new literal window are a
true pose distance, a squared center norm, and the two scalar checks. -/
theorem Registered.literal_copy_cut {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (σ : Equiv.Perm (Fin 11)) {B : Fin 3 → Fin 3 → ℝ} (hB : ColumnsOrthonormal B)
    (v : Fin 19 → ℝ) (hv : lengthSq v ≤ 2)
    {a b l t W : ℝ} (hl : l ≤ r) (ht : r ≤ t)
    (pose : distance (N11Shell.shellChart 1 v) (copy σ B) ≤ a)
    (hb : 0 ≤ b) (hlb : costAt l (lengthSq v) W ≤ b^2)
    (htb : costAt t (lengthSq v) W ≤ b^2)
    (margin : 8*debit t + b + a < l) : (∑ j, v j * h.unitDirection j) ≤ W := by
  have hd : lengthSq h.unitDirection = 1 := h.unitDirection_unit
  have hπ (i : Fin 11) :
      N11Shell.al h.unitDirection i * r + N11Shell.al v i * 1 ≤ Real.pi := by
    have hu := angular_row_bound (hd.trans_le (by norm_num)) i
    have hx := mul_le_mul hu h.upper h.pos.le (by norm_num)
    linarith only [hx,angular_row_bound hv i,Real.pi_gt_three]
  have hw : 8 * debit r + b + a < r := by unfold debit at margin ⊢; linarith only [hl,ht,margin]
  refine h.copy_cut σ hB v hπ pose hb ?_ hw
  intro hc
  exact (distance_linear hd r h.pos.le v hc.le).trans (endpoint_max hl ht hlb htb)

/-- Common condition on a whole radius interval, avoiding per-shell
Bernstein subdivisions in checking the geometric nearest-copy sign.
The label and pose are still inputs. The chart coordinates must describe
the same center used for the tested linear inequality. -/
theorem Registered.copy_from_scalar {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (σ : Equiv.Perm (Fin 11)) {B : Fin 3 → Fin 3 → ℝ} (hB : ColumnsOrthonormal B)
    (v : Fin 19 → ℝ) (hv : lengthSq v ≤ 2)
    {l W : ℝ} (hl : 1/4 ≤ l) (hr : l ≤ r)
    (pose : distance (N11Shell.shellChart 1 v) (copy σ B) ≤ 1/10^6)
    (cut : lengthSq v ≤ 2*l*(W - 2/10^6)) :
    (∑ j, v j * h.unitDirection j) ≤ W := by
  have hn : 0 ≤ lengthSq v := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hh : 0 ≤ W - 2/10^6 := by
    by_contra! ht
    exact (not_lt.mpr (hn.trans cut)) (mul_neg_of_pos_of_neg (by linarith only [hl]) ht)
  have hc : lengthSq v ≤ 2*r*(W - 2/10^6) := cut.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) hh)
  have he : costAt r (lengthSq v) W ≤ (r - 15/10^7)^2 := by
    have hx := mul_le_mul_of_nonneg_left h.upper h.pos.le
    unfold costAt scaleUp
    linarith only [hc,hx,h.pos]
  have hp : 8*debit r + (r-15/10^7) + 1/10^6 < r := by
    unfold debit
    linarith only [h.upper]
  exact h.literal_copy_cut σ hB v hv le_rfl le_rfl pose
    (by linarith only [hr,hl] : 0 ≤ r - 15/10^7) he he hp

end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.literal_copy_cut

#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.copy_from_scalar

-- Begin ShellPhysicalPose.lean

/-! Bind a checked packet to a single permutation and orthogonal pose,
using only 3D Euclidean arithmetic and the coordinate Taylor estimate. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Literal
open Frame33 Frame33.PoseData N11ArchiveKernel Metric
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
variable (p : Pose) (hp : valid p)

def vec (p : Pose) (j : Fin 19) := ((p.u.getD j.val 0 : Int) : ℝ) / p.v
def mat (p : Pose) (i k : Fin 3) := (p.b i k : ℝ) / p.z

def labeling (hp : valid p) : Equiv.Perm (Fin 11) :=
  ⟨p.σ, p.τ, fun i => (hp.2.2.2.1 i).2, fun i => (hp.2.2.2.1 i).1⟩

include hp

theorem vpos : (0:ℝ) < p.v := by exact_mod_cast hp.1
theorem zpos : (0:ℝ) < p.z := by exact_mod_cast hp.2.1
theorem mpos (i : Fin 11) : (0:ℝ) < (p.w i).m := by
  exact_mod_cast (hp.2.2.2.2.2 i).1

theorem matrix : ColumnsOrthonormal (mat p) := by
  intro i j
  have hc := hp.2.2.2.2.1 i j
  simp only [mat, div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Link.sum_cast]
  rw [hc]
  split
  · rw [Int.cast_mul]
    exact div_self (mul_pos (zpos p hp) (zpos p hp)).ne'
  · simp

theorem center_row (i : Fin 11) (k : Fin 3) :
    ((p.w i).c k : ℝ) / (p.w i).m = N11Shell.P i k := by
  rw [← Link.chart_center]
  exact (div_eq_div_iff (mpos p hp i).ne' (Link.positive' i k).ne').2
    (by exact_mod_cast ((hp.2.2.2.2.2 i).2.2 k).1)

theorem tangent_row (i : Fin 11) (k : Fin 3) :
    ((p.w i).d k : ℝ) / (p.w i).m = N11Shell.tang (vec p) i k := by
  rw [← Link.tang_eq]
  simp only [Frame.push,Link.T,Link.row,vec,div_mul_div_comm,← Finset.sum_div]
  rw [← Link.dot_cast 19 (atRow i k).a p.u (atRow_valid i k).2.1 hp.2.2.1]
  exact (div_eq_div_iff (mpos p hp i).ne'
    (mul_pos (Link.positive' i k) (vpos p hp)).ne').2
    (by exact_mod_cast ((hp.2.2.2.2.2 i).2.2 k).2.1)

theorem target_row (i : Fin 11) (k : Fin 3) :
    ((p.w i).t k : ℝ) / (p.w i).m = lin (mat p) (N11Shell.P (p.σ i)) k := by
  unfold lin
  simp only [← center_row p hp, mat, div_mul_div_comm, ← Finset.sum_div]
  rw [div_eq_div_iff (mpos p hp i).ne' (mul_pos (zpos p hp) (mpos p hp (p.σ i))).ne']
  have he := congrArg (fun z : Int => (z:ℝ)) ((hp.2.2.2.2.2 i).2.2 k).2.2.1
  simpa only [Int.cast_mul,Link.sum_cast] using he

theorem speed_row (i : Fin 11) :
    (score (p.w i) : ℝ) / ((p.w i).m : ℝ)^2 = N11Shell.al (vec p) i ^ 2 := by
  rw [N11Shell.al, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [score, Link.sum_cast, Int.cast_pow, ← tangent_row p hp, div_pow, Finset.sum_div]

theorem speed_limit (i : Fin 11) : N11Shell.al (vec p) i ^ 2 ≤ 26/100 := by
  rw [← speed_row p hp i, div_le_div_iff₀ (sq_pos_of_pos (mpos p hp i)) (by norm_num)]
  exact_mod_cast (hp.2.2.2.2.2 i).2.1

omit hp in
theorem scale_error {m q c d t : Int} (hm : 0 < (m:ℝ))
    (h : (extended m q c d t).natAbs * (10^15:Int) ≤ 5 * 6227020800 * m^13) :
    |Osc.poly ((q:ℝ)/(m:ℝ)^2) ((c:ℝ)/m) ((d:ℝ)/m) - (t:ℝ)/m| ≤ 5 / 10^15 := by
  have he : Osc.poly ((q:ℝ)/(m:ℝ)^2) ((c:ℝ)/m) ((d:ℝ)/m) - (t:ℝ)/m =
      (extended m q c d t:ℝ) / (6227020800 * (m:ℝ)^13) := by
    simp only [Osc.poly,extended,taylor,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_ofNat]
    field_simp
    <;> ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 6227020800*(m:ℝ)^13),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have hb := (Int.cast_le (R := ℝ)).mpr h
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_natAbs, Int.cast_abs, mul_assoc] using hb

variable (ext : ∀ (i : Fin 11) (k : Fin 3),
    let a := p.w i
    (extended a.m (score a) (a.c k) (a.d k) (a.t k)).natAbs * (10^15:Int) ≤ 5 * 6227020800 * a.m^13)
include ext

theorem chart_error (i : Fin 11) (k : Fin 3) :
    |N11Shell.shellChart 1 (vec p) i k - lin (mat p) (N11Shell.P (p.σ i)) k| ≤
      6 / 10^15 := by
  have h1 := Osc.site (vec p) i k (speed_limit p hp i)
  have h2 := scale_error (mpos p hp i) (ext i k)
  rw [speed_row p hp i, center_row p hp i k, tangent_row p hp i k,
      target_row p hp i k] at h2
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1],
    by linarith only [(abs_le.mp h1).2, (abs_le.mp h2).2]⟩

omit ext in
theorem target_error (i : Fin 11) (k : Fin 3) :
    |lin (mat p) (N11Shell.P (p.σ i)) k - lin (mat p) (corrected (p.σ i)) k| ≤
      3 / 10^15 := by
  have norm : ∑ j, mat p k j ^ 2 = 1 := by
    have h : ColumnsOrthonormal (fun i j => mat p j i) := rows_to_cols _ (matrix p hp)
    simpa only [pow_two,if_true] using h k k
  have hl (j : Fin 3) : |mat p k j| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow,← norm]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (mat p k l)) (Finset.mem_univ j)
  unfold lin
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, (1/10^15 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, abs_sub_comm]
      have he := Link.center_error (p.σ i) j
      rw [Link.chart_center] at he
      exact (mul_le_of_le_one_left (abs_nonneg _) (hl j)).trans he
    _ ≤ _ := by norm_num

theorem physical (i : Fin 11) (k : Fin 3) :
    |N11Shell.shellChart 1 (vec p) i k - copy (labeling p hp) (mat p) i k| ≤ 9/10^15 := by
  change |N11Shell.shellChart 1 (vec p) i k - lin (mat p) (corrected (p.σ i)) k| ≤ _
  have h1 := chart_error p hp ext i k
  have h2 := target_error p hp i k
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1],
    by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]⟩

theorem aligned : distance (N11Shell.shellChart 1 (vec p))
      (copy (labeling p hp) (mat p)) ≤ 2 / 10^13 := by
  let x := N11Shell.shellChart 1 (vec p)
  let y := copy (labeling p hp) (mat p)
  have hx : OnUnitSphere x := N11Shell.shellChart_unit _ _
  have hy : OnUnitSphere y := copy_unit _ (matrix p hp)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [distance_sq]
  calc
    _ ≤ ∑ _i : Fin 11, (4 * (18/10^15 : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      have hb : Transfer.chord (x i) (y i) ≤ 18/10^15 :=
        (Transfer.chord_le (by norm_num) (physical p hp ext i)).trans (by norm_num)
      have hh := pow_le_pow_left₀ (show 0 ≤ Transfer.chord (x i) (y i) from Real.sqrt_nonneg _) hb 2
      rw [Transfer.chord_sq] at hh
      exact (RootCover.angle_square_bound (hx i) (hy i)).trans
        (mul_le_mul_of_nonneg_left hh (by norm_num))
    _ ≤ _ := by norm_num

end
end Thomson.DelaunayHandoff.ShellPhysical.Literal
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Literal.aligned

-- Begin ShellPhysicalWindows.lean

/-! All 192 threshold rows are enforced at the physical radius. This
module does not assume a previous shell energy result. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Literal
open Frame33 Frame33.PoseData N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem squared (p : Pose) (hp : valid p) :
    lengthSq (vec p) = (mass p : ℝ) / (p.v : ℝ)^2 := by
  rw [mass, Link.dot_cast 19 p.u p.u hp.2.2.1 hp.2.2.1]
  simp only [lengthSq,vec,sq,div_mul_div_comm,Finset.sum_div]

theorem vec_le (n : Fin 8) : lengthSq (vec (pose n)) ≤ 2 := by
  rw [squared _ (valid_all n), div_le_iff₀ (sq_pos_of_pos (vpos _ (valid_all n)))]
  exact_mod_cast norm_check n

def threshold (i : Fin 192) : ℝ := (cost i : ℝ) / grid
def lowerEdge (i : Fin 192) : ℝ := (lo i : ℝ) / 100

theorem window (i : Fin 192) :
    lengthSq (vec (pose (index i))) ≤ 2 * lowerEdge i * (threshold i - 2/10^6) := by
  have hv := vpos _ (valid_all (index i))
  have hg : (0:ℝ) < grid := by norm_num [grid]
  have h : (100:ℝ) * 1000000 * grid * mass (pose (index i)) ≤
      2 * (lo i : ℝ) * ((cost i:ℝ) * 1000000 - (grid:ℝ) * 2) * ((pose (index i)).v:ℝ)^2 := by
    exact_mod_cast price_check i
  rw [squared _ (valid_all _)]
  unfold threshold lowerEdge
  field_simp
  linarith only [h]

/-- Order is group 0 on edges 43–69 followed by group 1 on edges 49–69,
with four poses in index order on each edge. Every radius at or above
the indexed lower edge is included. -/
theorem all_windows {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (i : Fin 192) (hr : lowerEdge i ≤ r) :
    (∑ j, vec (pose (index i)) j * h.unitDirection j) ≤ threshold i := by
  have hl : 1/4 ≤ lowerEdge i := by
    have hs : (25:ℝ) ≤ lo i := by exact_mod_cast lower_check i
    unfold lowerEdge
    linarith only [hs]
  have hp := valid_all (index i)
  exact h.copy_from_scalar (labeling _ hp) (matrix _ hp) _ (vec_le _) hl hr
    ((aligned _ hp (ext_check _)).trans (by norm_num)) (window i)

end
end Thomson.DelaunayHandoff.ShellPhysical.Literal
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Literal.all_windows

-- Begin ShellPhysicalTight.lean

/-! Extra accuracy for the two-percent annuli below 0.42. Here the smallest
difference between the activation threshold and n/(2L) is about 7.65e-12.
The chord estimate keeps each three-component norm intact. -/
namespace Thomson.DelaunayHandoff.ShellPhysical
open N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace Transfer

theorem chord_factor {x y v : Fin 3 → ℝ} {s : ℝ}
    (h : ∀ k, x k - y k = s * v k) : chord x y = |s| * speed v := by
  unfold chord sqDistance
  simp_rw [h,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem exp_chord (a b x y : Fin 3 → ℝ) (hb : ∑ k, b k ^ 2 = 1) :
    chord (expRow a x) (expRow b y) ≤ chord a b + 4 * chord x y := by
  let u := expRow b x
  let v := fun k => Real.cos (speed y) * b k + Real.sinc (speed x) * x k
  let w := fun k => Real.cos (speed y) * b k + Real.sinc (speed y) * x k
  have h0 : chord (expRow a x) u ≤ chord a b := by
    rw [chord_factor (s:=Real.cos (speed x)) (v:=fun k => a k-b k) (fun k => by
      unfold u expRow; ring)]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  have h1 : chord u v ≤ chord x y := by
    rw [chord_factor (s:=Real.cos (speed x)-Real.cos (speed y)) (v:=b)
      (fun k => by unfold u v expRow; ring)]
    rw [show speed b = 1 from by rw [speed, hb, Real.sqrt_one], mul_one]
    exact (Real.abs_cos_sub_cos_le _ _).trans (speed_sub x y)
  have h2 : chord v w ≤ 2 * chord x y := by
    rw [chord_factor (s:=Real.sinc (speed x)-Real.sinc (speed y)) (v:=x)
      (fun k => by unfold v w; ring)]
    have ht := sinc_delta (speed x) (speed y)
    rw [abs_of_nonneg (show 0 ≤ speed x from Real.sqrt_nonneg _)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (speed_sub x y) (by norm_num))
  have h3 : chord w (expRow b y) ≤ chord x y := by
    rw [chord_factor (s:=Real.sinc (speed y)) (v:=fun k => x k-y k)
      (fun k => by unfold w expRow; ring)]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_sinc_le_one _)
  linarith only [h0,h1,h2,h3,chord_triangle (expRow a x) u (expRow b y),
    chord_triangle u v (expRow b y), chord_triangle v w (expRow b y)]

end Transfer

namespace Registered
open Transfer Metric
variable {p : Configuration 11} {r : ℝ} (h : Registered p r)

theorem accurate_row (i : Fin 11) :
    chord (h.q i) (h.shadow i) ≤ 2/10^15 + (252/10^14)*r := by
  let x := fun k => r * h.u i k
  let y := fun k => r * N11Shell.tang h.unitDirection i k
  have hstep (k : Fin 3) : |x k - y k| ≤ 36/10^14 * r := by
    unfold x y
    rw [← mul_sub,abs_mul,abs_of_pos h.pos,mul_comm _ r]
    exact mul_le_mul_of_nonneg_left (h.shadow_tangent i k) h.pos.le
  have hc : chord x y ≤ 63/10^14 * r := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) h.pos.le)
    rw [chord_sq]
    calc
      _ ≤ ∑ _k : Fin 3, (36/10^14 * r)^2 := Finset.sum_le_sum fun k _ =>
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hstep k) _)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith only [sq_nonneg r]
  have hb : chord (corrected i) (Link.C i) ≤ 2/10^15 :=
    (Transfer.chord_le (by norm_num) (Link.center_error i)).trans (by norm_num)
  rw [← h.inverse_exp i,shadow,← archive_exp h.unitDirection h.pos.le i]
  apply (exp_chord _ _ x y (by rw [Link.chart_center]; exact N11Shell.P_unit i)).trans
  linarith only [hb,hc]

theorem accurate_distance (hr : r ≤ 21/50) : distance h.q h.shadow ≤ 71/10^13 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [distance_sq]
  calc
    _ ≤ ∑ _i : Fin 11, 4 * (1061/10^15 : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (RootCover.angle_square_bound (h.q_unit i) (h.shadow_unit i)).trans
      have ht : chord (h.q i) (h.shadow i) ≤ 1061/10^15 := by
        linarith only [h.accurate_row i,hr]
      have hs := pow_le_pow_left₀ (show 0 ≤ chord (h.q i) (h.shadow i)
          from Real.sqrt_nonneg _) ht 2
      rw [chord_sq] at hs
      exact mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by norm_num

theorem tight_copy {B : Fin 3 → Fin 3 → ℝ} (σ : Equiv.Perm (Fin 11))
    (hB : ColumnsOrthonormal B) (v : Fin 19 → ℝ) (hv : lengthSq v ≤ 2)
    {l W : ℝ} (hl : 32/100 ≤ l) (hr : l ≤ r) (ht : r ≤ 21/50)
    (pose : distance (N11Shell.shellChart 1 v) (copy σ B) ≤ 2/10^13)
    (cut : lengthSq v ≤ 2*l*(W-76/10^13)) :
    (∑ j, v j * h.unitDirection j) ≤ W := by
  by_contra! hw
  have hn : 0 ≤ lengthSq v := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hh : 0 ≤ W - 76/10^13 := by
    by_contra! ht'
    exact (not_lt.mpr (hn.trans cut)) (mul_neg_of_pos_of_neg (by linarith only [hl]) ht')
  have hc : lengthSq v ≤ 2*r*(W - 76/10^13) := cut.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hr]) hh)
  have he : costAt r (lengthSq v) W ≤ (r - 74/10^13)^2 := by
    have hx := mul_le_mul_of_nonneg_left ht h.pos.le
    unfold costAt scaleUp
    linarith only [hc,hx,h.pos]
  have hπ (i : Fin 11) :
      N11Shell.al h.unitDirection i * r + N11Shell.al v i * 1 ≤ Real.pi := by
    have hu := angular_row_bound (show lengthSq h.unitDirection ≤ 2 from
      h.unitDirection_unit.trans_le (by norm_num)) i
    have hx := mul_le_mul hu ht h.pos.le (by norm_num)
    linarith only [hx,angular_row_bound hv i,Real.pi_gt_three]
  let z := N11Shell.shellChart 1 v
  have hz : OnUnitSphere z := N11Shell.shellChart_unit 1 v
  have hd : distance h.shadow z ≤ r - 74/10^13 := by
    apply le_of_sq_le_sq _ (by linarith only [hl,hr])
    rw [distance_sq]
    refine le_trans ?_ ((distance_linear h.unitDirection_unit r h.pos.le v hw.le).trans he)
    apply Finset.sum_le_sum
    intro i _
    simpa only [one_mul,shadow,z] using
      Metric.shell_contraction h.unitDirection v r 1 h.pos.le zero_le_one i (hπ i)
  have hx := (h.nearest_bound σ hB).trans (triangle h.q_unit hz (copy_unit σ hB))
  have hy := triangle h.q_unit h.shadow_unit hz
  linarith only [hx,hy,hd,pose,h.accurate_distance ht]

end Registered
end
end Thomson.DelaunayHandoff.ShellPhysical
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Registered.tight_copy

-- Begin ShellPhysicalApply.lean

namespace Thomson.DelaunayHandoff.ShellPhysical.Literal
open Frame33 Frame33.PoseData N11ArchiveKernel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def tightThreshold (i : Fin 20) : ℝ := (tightCost i : ℝ) / 10^13
def tightEdge (i : Fin 20) : ℝ := (tightLo i : ℝ) / 100

theorem tight_window (i : Fin 20) :
    lengthSq (vec (pose (tightIdx i))) ≤ 2 * tightEdge i * (tightThreshold i - 76/10^13) := by
  have hv := vpos _ (valid_all (tightIdx i))
  have h : (100:ℝ) * 10^13 * mass (pose (tightIdx i)) ≤
      2 * (tightLo i : ℝ) * ((tightCost i:ℝ) - 76) * ((pose (tightIdx i)).v:ℝ)^2 := by
    exact_mod_cast tight_check i
  rw [squared _ (valid_all _)]
  unfold tightThreshold tightEdge
  field_simp
  linarith only [h]

/-- The five ordered 2% annuli, each with its four original centers. -/
theorem all_tight {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (i : Fin 20) (hr : tightEdge i ≤ r) (ht : r ≤ 21/50) :
    (∑ j, vec (pose (tightIdx i)) j * h.unitDirection j) ≤ tightThreshold i := by
  have hl : 32/100 ≤ tightEdge i := by
    have hs : (32:ℝ) ≤ tightLo i := by exact_mod_cast tight_lower i
    unfold tightEdge
    linarith only [hs]
  have hp := valid_all (tightIdx i)
  exact h.tight_copy (labeling _ hp) (matrix _ hp) _ (vec_le _) hl hr ht
    (aligned _ hp (ext_check _)) (tight_window i)

/-- These are conjunctions of geometric halfspaces only. A signed
multiplier must still have the right sign at the common direction. -/
structure Cone (r : ℝ) (v : Fin 19 → ℝ) : Prop where
  unit : (∑ j, v j ^ 2) = 1
  early : ∀ i : Fin 20, tightEdge i ≤ r → r ≤ 21/50 →
      (∑ j, vec (pose (tightIdx i)) j * v j) ≤ tightThreshold i
  late : ∀ i : Fin 192, lowerEdge i ≤ r →
      (∑ j, vec (pose (index i)) j * v j) ≤ threshold i

theorem cone {p : Configuration 11} {r : ℝ} (h : Registered p r) :
    Cone r h.unitDirection :=
  ⟨h.unitDirection_unit,all_tight h,all_windows h⟩

open BridgeMove

/-- A sufficient direction-only price for any of the middle annuli.
It has no assumption of stationarity for the comparison chart point. -/
def ShellPrice (a b : ℝ) : Prop :=
  ∀ (r : ℝ) (v : Fin 19 → ℝ), a ≤ r → r ≤ b → Cone r v →
    Cap (N11Shell.shellChart r v) (283449/500000) →
    energy (N11Shell.shellChart r v) ≤ comparisonU + 16 / 10^21 →
    comparisonU + 16 / 10^21 ≤ energy (N11Shell.shellChart r v)

theorem band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 37/50)
    (hc : CapChain.PhysicalPrices comparisonU) (price : ShellPrice a b) :
    RootCover.Band a b :=
  physical_price ha hab hb hc
    (fun _ _ h _ hr ht => price _ _ hr ht (cone h))

theorem endpoint
    (pricing : ∀ (v : Fin 19 → ℝ), Cone (14630727/20000000) v →
      Cap (N11Shell.shellChart (14630727/20000000) v) (283449/500000) →
      energy (N11Shell.shellChart (14630727/20000000) v) ≤ comparisonU + 1001/10^9 → False) :
    BridgeMove.Endpoint :=
  endpoint_of_shadow (fun _ h => pricing _ (cone h))

end
end Thomson.DelaunayHandoff.ShellPhysical.Literal
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Literal.cone
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Literal.band
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Literal.endpoint
