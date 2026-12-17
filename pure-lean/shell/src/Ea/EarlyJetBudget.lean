import EarlyJetEdges
namespace Thomson.EarlyJet.Packed
open Packet Finset Four
noncomputable section
set_option maxHeartbeats 1100000

def pay (i j : S) := (t4 i j:ℝ)/m

theorem balance (x : S → ℝ) :
    edges univ (fun i j => pay i j * (x i + x j)) =
      ∑ i, ((g4 i:ℝ)/m) * x i := by
  have ht (i : S) : (g4 i:ℝ)/m =
      (∑ j : S, if i < j then pay i j else 0) + ∑ j : S, if j < i then pay j i else 0 := by
    simp only [g4,isum,List.sum_ofFn, Int.cast_sum,Int.cast_add,Int.cast_ite,Int.cast_zero,
      sum_add_distrib,add_div,sumFrac,pay,ite_div,zero_div]
  simp only [ht,edges,add_mul,mul_add,sum_mul,ite_mul,zero_mul,sum_add_distrib]
  have H (i j : S) : (if i < j then pay i j * x i + pay i j * x j else 0) =
      (if i < j then pay i j * x i else 0) + (if i < j then pay i j * x j else 0) := by
    split <;> simp
  simp only [H,sum_add_distrib]
  conv_rhs => rhs; rw [sum_comm]

theorem distribute (h : Register) (x : S → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ht : (∑ i, x i) ≤ 1 + 74/10^15) :
    edges univ (fun i j => pay i j * (x i + x j)) ≤ 104 := by
  rw [balance]
  have q := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right
    (show (g4 i:ℝ)/m ≤ 103 by rw [div_le_iff₀ mPos];exact_mod_cast h.pay i) (hx i))
  rw [← mul_sum] at q
  linarith only [q,ht]

theorem quart (h : Register) {u : Dir} (hu : (∑ i, u i ^ 2) = 1)
    {i j : S} (hij : i < j) {k : Derivatives} {p : Raw}
    (h1 : k.b1 = (k1 i j:ℝ)/zz i j)
    (h2 : k.b2 = (k2 i j:ℝ)/zz i j)
    (h3 : k.b3 = (k3 i j:ℝ)/zz i j)
    (hc : |p.c| ≤ 1) (hl : p.l = rawL i j u) (hr : p.w = rawR i j u)
    (hx : 0 ≤ p.x) (hy : 0 ≤ p.y) (hd : |p.d| ≤ (p.x+p.y)/2)
    (hm : p.x + p.y ≤ 1+74/10^15) :
    -(W u * (pay i j * (p.x+p.y))) ≤ Four.q4 k p.dot1 p.dot2 p.dot3 p.dot4 := by
  have hw := min_W hu
  have hv := k_positive h hij
  rw [← h1, ← h2, ← h3] at hv
  have hz := left_cov hu i j
  rw [← hl,← hr] at hz
  have hp := fourth (k:=k) (p:=p) hv.1 hv.2.1 hv.2.2 hx hy hc hd
    (by linarith : p.x+p.y ≤ 27*W u) hz.1 hz.2.1 hz.2.2
  refine le_trans ?_ hp
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pays4 hij k h1 h2 h3) (by linarith : 0 ≤ W u))
    (add_nonneg hx hy)
  unfold pay
  linarith only [hh]

theorem edge4 (h : Register) {u : Dir} (hu : (∑ i, u i ^ 2) = 1)
    (x : S → ℝ) (hx : ∀ i, 0 ≤ x i) (ht : (∑ i, x i) ≤ 1+74/10^15)
    (f : S → S → ℝ) (hf : ∀ i j, i < j → -(W u * (pay i j*(x i+x j))) ≤ f i j) :
    -(104 * W u) ≤ edges univ f := by
  have hp := min_W hu
  have bound := mul_le_mul_of_nonneg_left (distribute h x hx ht) (by linarith : 0 ≤ W u)
  refine le_trans (b:=-(W u * edges univ (fun i j => pay i j*(x i+x j)))) (by linarith only [bound]) ?_
  unfold edges
  rw [mul_sum,← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hij
  · exact hf i j hij
  · simp

theorem edge0 (k : S → S → Derivatives) (hk : ∀ i j, i < j →
    (k i j).v = (k0 i j:ℝ)/zz i j) :
    40596450508190617/10^15 ≤ edges univ (fun i j => (k i j).v) := by
  have c : 40596450508190617/10^15 ≤ (g0:ℝ)/scale := by norm_num [floor0,scale]
  refine c.trans ?_
  unfold edges
  simp only [g0,eSum,isum,List.sum_ofFn,Int.cast_sum,sumFrac]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with hij
  · rw [hk i j hij, t0, div_le_iff₀ sPos]
    have h := floorVal (z:=k0 i j * scale) (zz_pos hij)
    rw [Int.cast_mul,mul_div_right_comm] at h
    exact h
  · simp

end
end Thomson.EarlyJet.Packed
