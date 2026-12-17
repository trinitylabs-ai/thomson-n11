import EarlyJetFour

/-! Charge each quartic on its two sites. The upper price is a joint
quadratic estimate in three linear forms, eliminating the degree-four
coefficient array. -/
namespace Thomson.EarlyJet.Four
open Finset
noncomputable section
set_option maxHeartbeats 800000

def charge (k : Derivatives) (A B : ℝ) :=
  9/2*k.b1 + k.b2*(9*A+B)/18 + 3*k.b3*A

private theorem sqrt_prod {v w a b h : ℝ} (ha : v^2 ≤ a*h) (hb : w^2 ≤ b*h) :
    2*v*w ≤ (9*a+b)*h/3 := by
  nlinarith [sq_nonneg (3*v-w)]

theorem fourth {p : Raw} {k : Derivatives} {A B W : ℝ}
    (h₁ : 0 ≤ k.b1) (h₂ : 0 ≤ k.b2) (h₃ : 0 ≤ k.b3)
    (hx : 0 ≤ p.x) (hy : 0 ≤ p.y) (hc : |p.c| ≤ 1)
    (hd : |p.d| ≤ (p.x+p.y)/2) (hb : p.x+p.y ≤ 27*W)
    (ht : p.dot1^2 ≤ A*W) (hl : (p.l+3*p.w)^2 ≤ B*W)
    (hw : (3*p.l+p.w)^2 ≤ B*W) :
    -(charge k A B * W * (p.x+p.y)) ≤ q4 k p.dot1 p.dot2 p.dot3 p.dot4 := by
  let V := p.x+p.y
  have hv : 0 ≤ V := add_nonneg hx hy
  have hd4 : -(9/2*W*V) ≤ p.dot4 := by
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hc).1
      (show 0 ≤ p.x^2+6*p.x*p.y+p.y^2 by positivity)
    have hhd := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hv
    have hv2 := mul_le_mul_of_nonneg_right hb hv
    unfold Raw.dot4
    dsimp only [V] at *
    nlinarith only [hh,hhd,hv2,sq_nonneg (p.x-p.y)]
  have hd2 : -V ≤ p.dot2 := by
    have hh := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hv
    unfold Raw.dot2
    dsimp only [V] at *
    linarith only [hh,(abs_le.mp hd).1]
  have ht3 : -(A*W*V) ≤ p.dot1^2*p.dot2 := by
    have h' := mul_le_mul_of_nonneg_left hd2 (sq_nonneg p.dot1)
    linarith only [h',mul_le_mul_of_nonneg_right ht hv]
  have ht2 : -((9*A+B)*W*V/18) ≤ 2*p.dot1*p.dot3+p.dot2^2 := by
    have hx' := mul_le_mul_of_nonneg_right (sqrt_prod ht hl) hx
    have hy' := mul_le_mul_of_nonneg_right (sqrt_prod ht hw) hy
    unfold Raw.dot3
    dsimp only [V]
    linarith only [hx',hy',sq_nonneg p.dot2]
  change -(charge k A B * W * V) ≤ _
  unfold charge q4
  linarith only [mul_le_mul_of_nonneg_left hd4 h₁,
    mul_le_mul_of_nonneg_left ht2 h₂,mul_le_mul_of_nonneg_left ht3 h₃]

theorem margin {U r W v a b c d : ℝ}
    (hlo : 1/10000 ≤ r) (hhi : r ≤ 7/200)
    (hw : 39/1000 ≤ W)
    (h0 : U ≤ v) (h1 : -(22/10^8) ≤ a)
    (h2 : W - 1/10^12 ≤ b) (h3 : -(19*W+1/10^12) ≤ c)
    (h4 : -(104*W) ≤ d) :
    U + 1/1000*r^2 ≤ v+a*r+b*r^2+c*r^3+d*r^4-109*r^5 := by
  have hr : 0 ≤ r := by linarith
  have w : 0 ≤ W := by linarith
  have first : -(22/10000)*r^2 ≤ a*r := by
    rw [sq]
    have h : -(22/10000)*r ≤ a := by linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hr
  have rest : (8/1000)*r^2 ≤ b*r^2+c*r^3+d*r^4 := by
    have h : 8/1000 ≤ b+c*r+d*r^2 := by
      have hh := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 19*W+1/10^12 by positivity)
      have hhi2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hhi 2)
        (show 0 ≤ 104*W by positivity)
      linarith only [h2,hw,hh,hhi2,mul_le_mul_of_nonneg_right h3 hr,
        mul_le_mul_of_nonneg_right h4 (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r)]
  have last : 109*r^5 ≤ 47/10000*r^2 := by
    have h : 109*r^3 ≤ 47/10000 := by linarith only [pow_le_pow_left₀ hr hhi 3]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r)]
  linarith only [h0,first,rest,last,sq_nonneg r]

end
end Thomson.EarlyJet.Four
