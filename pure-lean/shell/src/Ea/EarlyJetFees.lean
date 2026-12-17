import EarlyJetPower
import EarlyJetQuartic
namespace Thomson.EarlyJet.Packed
open Finset Packet
noncomputable section
set_option maxHeartbeats 850000

def tariff (i j : S) (a b : ℤ) (p : C) :=
  ce (m*Ω*(a*ll i j p+b*ww i j p)^2) (dd i j ^ 2 * weight p)

def rawL (i j : S) (u : Dir) := ∑ p, (ll i j p:ℝ)/dd i j * u p
def rawR (i j : S) (u : Dir) := ∑ p, (ww i j p:ℝ)/dd i j * u p

theorem paid_row (i j : S) (a b : ℤ) (p : C) :
    ((a:ℝ)*((ll i j p:ℝ)/dd i j) + (b:ℝ)*((ww i j p:ℝ)/dd i j))^2 ≤
      ((tariff i j a b p:ℝ) / m) * w p := by
  have hp := w_pos p
  have hm := mPos
  have ho := wPos
  have hd := dd_pos i j
  have h := ceilVal (z:=m*Ω*(a*ll i j p + b*ww i j p)^2) (d:=dd i j ^ 2 * weight p)
    (by push_cast; positivity)
  rw [tariff]
  push_cast at h
  unfold w
  field_simp at h ⊢
  linarith only [h]

theorem paid_cov {u : Dir} (hu : (∑ i, u i ^ 2) = 1)
    (i j : S) (a b : ℤ) :
    ((a:ℝ)*rawL i j u+(b:ℝ)*rawR i j u)^2 ≤
      (Packet.cov i j a b:ℝ) / m * W u := by
  let f (p : C) := ((a:ℝ)*((ll i j p:ℝ)/dd i j) + (b:ℝ)*((ww i j p:ℝ)/dd i j))
  let c := (a:ℝ)*rawL i j u + (b:ℝ)*rawR i j u
  have hf : (∑ p, f p * u p) = c := by
    simp only [f, c,rawL,rawR,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  have hg : (∑ p, (tariff i j a b p:ℝ)/m) = (Packet.cov i j a b:ℝ)/m := by
    rw [← sumFrac,Packet.cov,isum,List.sum_ofFn,Int.cast_sum]
    rfl
  have hh (p : C) := quad_sq (wpos p) (paid_row i j a b p) (u p) (W u) (-c)
  have ht := sum_le_sum (s:=univ) (fun p _ => hh p)
  change ∑ p, -((tariff i j a b p:ℝ)/m * W u ^ 2 + w p * (-c*u p)^2) ≤
    ∑ p, 2*(-c)*W u * (f p*u p) at ht
  have he (p : C) : w p * (-c * u p)^2 = c^2 * (w p * u p^2) := by ring
  simp only [sum_neg_distrib,sum_add_distrib,he,← mul_sum,← sum_mul,hf,hg] at ht
  have hp : 0 < W u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 39/1000) (min_W hu)
  change c^2 ≤ _
  apply le_of_mul_le_mul_left _ hp
  unfold W at *
  linarith only [ht]

theorem left_cov {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (i j : S) :
    (rawL i j u+rawR i j u)^2 ≤ (first i j:ℝ) / m * W u ∧
    (rawL i j u+3*rawR i j u)^2 ≤ (second i j:ℝ) / m * W u ∧
    (3*rawL i j u+rawR i j u)^2 ≤ (second i j:ℝ) / m * W u := by
  have hp : 0 ≤ W u := le_trans (by norm_num : (0:ℝ) ≤ 39/1000) (min_W hu)
  have a := paid_cov hu i j 1 1
  have b := paid_cov hu i j 1 3
  have c := paid_cov hu i j 3 1
  norm_num only [Int.cast_one, Int.cast_ofNat, one_mul] at a b c
  refine ⟨a,le_trans b ?_,le_trans c ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hp
    apply div_le_div_of_nonneg_right _ mPos.le
    exact_mod_cast le_max_right (Packet.cov i j 3 1) (Packet.cov i j 1 3)
  · apply mul_le_mul_of_nonneg_right _ hp
    apply div_le_div_of_nonneg_right _ mPos.le
    exact_mod_cast le_max_left (Packet.cov i j 3 1) (Packet.cov i j 1 3)

theorem pays4 {i j : S} (hij : i < j) (k : Four.Derivatives)
    (h1 : k.b1 = (k1 i j:ℝ)/zz i j)
    (h2 : k.b2 = (k2 i j:ℝ)/zz i j)
    (h3 : k.b3 = (k3 i j:ℝ)/zz i j) :
    Four.charge k ((first i j:ℝ) / m) ((second i j:ℝ) / m) ≤ (t4 i j:ℝ) / m := by
  have hp := zz_pos hij
  have hm := mPos
  have h := ceilVal (z:=81*m*k1 i j + k2 i j*(9*first i j+second i j) + 54*k3 i j*first i j)
    (d:=18*zz i j) (by push_cast; positivity)
  rw [Four.charge,h1,h2,h3,t4]
  push_cast at h
  field_simp at h ⊢
  linarith only [h]

end
end Thomson.EarlyJet.Packed
