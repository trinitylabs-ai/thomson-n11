import EarlyJetFour

/-! One polynomial sum-of-squares interpolation for every radius.
A local witness at scale H controls orders 5,6 simultaneously. The terms of
orders 7,8 are bounded by weighted Frobenius charges. The global Gram has
only two blocks of variables, linear and quadratic. -/
namespace Thomson.EarlyJet.Collar
open Finset Four
noncomputable section
set_option maxHeartbeats 900000

def H : ℝ := 2200001/10000000
theorem Hpos : 0 < H := by norm_num [H]
theorem Hsquare {r p : ℝ} (hr : 0 ≤ r) (hh : r ≤ 11/50)
    (hp : 0 ≤ p) (hq : p ≤ 1+74/10^15) : (r/H)^2*p ≤ 1 := by
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos Hpos _)]
  refine (mul_le_mul (pow_le_pow_left₀ hr hh 2) hq hp (sq_nonneg _)).trans ?_
  norm_num [H]

theorem Ht {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 11/50) : 0 ≤ r/H ∧ r/H ≤ 1 :=
  ⟨div_nonneg hr Hpos.le, (div_le_one Hpos).mpr (hh.trans (by norm_num [H]))⟩

def rest (z : Series) (r : ℝ) :=
  r * z 5 + r^2 * z 6 - r^3 * |z 7| - r^4 * |z 8|

theorem two_more (z : Series) (r : ℝ) :
    tval z r 7 - tax z r 7 9 = tval z r 5 + r^4 * rest z r := by
  have h : Ico 7 9 = ({7,8}: Finset ℕ) := by decide
  rw [tax,h,sum_pair (by decide),show tval z r 7 = _ from tval_succ z r 6,
    show tval z r 6 = _ from tval_succ z r 5,rest]
  ring

theorem gram {ι κ : Type} [Fintype ι] [Fintype κ] (A B : ι → ℝ) (D : κ → ℝ)
    (p t : ℝ) (ht : t^2*p ≤ 1) :
    0 ≤ (∑ i, A i ^ 2) + (∑ j, D j ^ 2) + t*(2*∑ i, A i*B i)
       + t^2*((∑ i, B i ^ 2) - p*(∑ j, D j ^ 2)) := by
  have h₁ := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (A i + t*B i))
  have h₂ := mul_nonneg (sub_nonneg.mpr ht)
    (sum_nonneg (s:=univ) fun j _ => sq_nonneg (D j))
  have he (i : ι) :
      (A i + t*B i)^2 = A i ^ 2 + 2*t*(A i*B i)+t^2*B i^2 := by ring
  simp only [he,sum_add_distrib,← mul_sum] at h₁
  linarith only [h₁,h₂]

theorem tail {s r k a : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hm : r*s ≤ H) (hk : 0 ≤ k)
    (ha : |a| ≤ k * s^(4+n)) : r^n * |a| ≤ H^n * k * (s^2)^2 := by
  refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hr _)).trans ?_
  have e : r^n * (k*s^(4+n)) = (r*s)^n * k * (s^2)^2 := by rw [mul_pow,pow_add]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr hs) hm _) hk) (sq_nonneg _)

/-- Only four signed comparisons and two norms are needed locally.
The 4th order part P may be signed, absorbing q4 immediately. -/
theorem local_lower {ι κ : Type} [Fintype ι] [Fintype κ] (A B : ι → ℝ) (D : κ → ℝ)
    (s r q4 J q7 q8 : ℝ) (z : Series)
    (hr : 0 ≤ r) (hh : r ≤ 11/50) (hs : 0 ≤ s) (hp : s^2 ≤ 1+74/10^15)
    (h7 : 0 ≤ q7) (h8 : 0 ≤ q8)
    (hz7 : |z 7| ≤ q7*s^7) (hz8 : |z 8| ≤ q8*s^8)
    (h4 : J + (∑ i, A i ^ 2) + (∑ j, D j ^ 2) +
      (H^3*q7+H^4*q8)*(s^2)^2 ≤ q4 + 1/10^7)
    (h5 : 2 * (∑ i, A i * B i) ≤ H * z 5 + 1/10^7)
    (h6 : (∑ i, B i ^ 2) - s^2*(∑ j, D j ^ 2) ≤ H^2 * z 6 + 1/10^7) :
    J - 3/10^7 ≤ q4 + rest z r := by
  have hm := Hsquare hr hh (sq_nonneg s) hp
  have hH : r*s ≤ H := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos Hpos _),one_mul,←mul_pow] at hm
    exact le_of_sq_le_sq hm Hpos.le
  have ha := tail (n:=3) hs hr hH h7 hz7
  have hb := tail (n:=4) hs hr hH h8 hz8
  obtain ⟨ht,ht'⟩ := Ht hr hh
  have ht2 := pow_le_pow_left₀ ht ht' 2
  have ha5 := mul_le_mul_of_nonneg_left h5 ht
  have ha6 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (r/H))
  have he : r/H*H = r := div_mul_cancel₀ _ Hpos.ne'
  rw [mul_add,←mul_assoc _ H,he] at ha5
  rw [mul_add,←mul_assoc _ (H^2),←mul_pow,he] at ha6
  unfold rest
  linarith only [ha,hb,h4,ha5,ha6,ht',ht2,gram A B D _ _ hm]

def score (q2 q3 q4 t : ℝ) :=
  q2/2 + t*H*q3 + t^2*(H^2*q4 + q2/2 - 2/10^4)

theorem endpoint {r q2 q3 q4 : ℝ} (hr : 0 ≤ r) (hh : r ≤ 11/50)
    (h2 : 38/1000 ≤ q2)
    (h : -(2/10^5) ≤ score q2 q3 q4 (r/H)) :
    18/10^5 ≤ q2 + r*q3 + r^2*q4 := by
  have ht := Ht hr hh
  have hz := pow_le_pow_left₀ ht.1 ht.2 2
  have hx := mul_nonneg (show 0 ≤ 1 - (r/H)^2 by linarith)
    (show 0 ≤ q2/2-2/10^4 by linarith)
  have he : r/H*H = r := div_mul_cancel₀ _ Hpos.ne'
  unfold score at h
  rw [he,mul_sub,mul_add,←mul_assoc (_^2) (H^2),←mul_pow,he] at h
  linarith only [h,hx]

theorem finish {a0 a1 a2 a3 a4 r U : ℝ}
    (hl : 7/200 ≤ r) (hh : r ≤ 11/50) (h0 : U ≤ a0) (h1 : -(22/10^8) ≤ a1)
    (h2 : 38/1000 ≤ a2) (he : -(2/10^5) ≤ score a2 a3 a4 (r/H)) :
    U + 9/10^8 ≤ a0 + a1*r + a2*r^2 + a3*r^3 + (a4 - 55*(3/10^7))*r^4 - 94/10^6*r^2 := by
  have hr : 0 ≤ r := by linarith
  have h := mul_le_mul_of_nonneg_left (endpoint hr hh h2 he) (sq_nonneg r)
  have g := mul_le_mul_of_nonneg_right h1 hr
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hh 2) (sq_nonneg r)
  have t := mul_le_mul_of_nonneg_right hl hr
  have s := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/200) hl 2
  linarith only [h0,h,g,f,t,s]

end
end Thomson.EarlyJet.Collar
