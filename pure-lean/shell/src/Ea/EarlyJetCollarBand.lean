import EarlyJetCollar
import EarlyJetFinal
/-! All physical and radial reasoning for the second annulus. The two
finite certificate targets are exposed as explicit coefficient inequalities.
No unknown cap is needed, since the center has a separation margin. -/
namespace Thomson.EarlyJet.Collar
open Finset Four Packed Packet
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open BridgeMove (move Cap cap_move)
open N11ArchiveKernel Transfer
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def row4 (u : Dir) (i j : S) : ℝ :=
  let v := actual u i j
  Four.q4 (deriv u i j) v.dot1 v.dot2 v.dot3 v.dot4

def higher (u : Dir) (r : ℝ) (i j : S) := row4 u i j + rest (jet u i j) r

theorem sum_price (u : Dir) (r : ℝ) :
    base u r 9 = T0 u + T1 u*r + T2 u*r^2 + T3 u*r^3 +
      edges univ (higher u r) * r^4 := by
  have h (i j : S) : retained u r 9 i j =
      (actual u i j).total (cost i j) r + rest (jet u i j) r * r^4 := by
    rw [retained,two_more,jet,flow_eq,Raw.eval_flow,mul_comm]
  have eq : base u r 9 = polynomial u r +
      edges univ (fun i j => rest (jet u i j) r) * r^4 := by
    simp only [base,polynomial,edges,h,sum_mul,ite_mul,zero_mul,←sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp
  have split : edges univ (higher u r) = T4 u +
      edges univ (fun i j => rest (jet u i j) r) := by
    simp only [higher,row4,T4,edges,←sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp
  rw [eq,assembled,split]
  ring

variable (J : Dir → PairRow → ℝ)
def LocalPrices : Prop :=
  ∀ u : Dir, (∑ i, u i ^ 2) = 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 11/50 →
    ∀ e ∈ data, J u e - 3/10^7 ≤ higher u r e.i e.j

def GlobalPrice : Prop :=
  ∀ u : Dir, (∑ i, u i ^ 2) = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    -(2/10^5) ≤ score (T2 u) (T3 u) (Packed.total (J u)) t

theorem price (loc : LocalPrices J) (glob : GlobalPrice J)
    {u : Dir} (hu : (∑ k, u k ^ 2) = 1) {r : ℝ} (hl : 7/200 ≤ r) (hh : r ≤ 11/50) :
    comparisonU + 9/10^8 ≤ energy (N11Shell.shellChart r u) := by
  have hr : 0 ≤ r := by linarith
  have hm := Ht hr hh
  obtain ⟨h₁,h₂,_⟩ := budget123 hu
  have h₂' : 38/1000 ≤ T2 u := by linarith only [min_W hu,h₂]
  refine le_trans ?_ (order9 hu hr (hh.trans (by norm_num [hi])))
  rw [sum_price,edges_data]
  refine (finish hl hh (budget0 u) h₁ h₂' (glob u hu _ hm.1 hm.2)).trans ?_
  exact sub_le_sub (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (total_bound _ _ (loc u hu r hr hh)) (by positivity))) le_rfl

theorem transfer {p : Configuration 11} {r : ℝ} (h : Registered p r)
    (hr : r ≤ 11/50) : energy h.shadow ≤ energy p + 1/10^8 := by
  have hm : 2*move N11Shell.P h.shadow ≤ (32/100)^2 := by
    have hh : move N11Shell.P h.shadow ≤ (1 + 74/10^15)*r^2 :=
      Literal.chart_move (v:=h.unitDirection) h.unitDirection_unit r
    linarith only [hh,pow_le_pow_left₀ h.pos.le hr 2]
  have hx : Cap h.shadow (522/1000 + 32/100) := cap_move N11Shell.P_unit h.shadow_unit
    Literal.center_bound (by norm_num) hm
  have hd (i : S) : chord (h.q i) (h.shadow i) ≤ 1/10^11 :=
    (h.shadow_error i).trans (by unfold debit; linarith only [hr])
  have hp (i j : S) (hij : i < j) :
      1/chord (h.shadow i) (h.shadow j) ≤ 1/chord (h.q i) (h.q j) + 8/10^11 := by
    have he : chord (h.shadow j) (h.q j) ≤ 1/10^11 := by
      rw [chord,sqDistance_comm]
      exact hd j
    have d₁ : chord (h.q i) (h.q j) ≤ chord (h.shadow i) (h.shadow j) + 2/10^11 := by
      linarith only [chord_triangle (h.q i) (h.shadow i) (h.q j),
        chord_triangle (h.shadow i) (h.shadow j) (h.q j),hd i,he]
    have d₂ : 55/100 ≤ chord (h.shadow i) (h.shadow j) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (sqDistance_nonneg _ _),sqDistance_eq_two_sub_dot (h.shadow_unit _) (h.shadow_unit _)]
      linarith only [hx i j hij.ne]
    have e₁ : chord (h.shadow i) (h.q i) ≤ 1/10^11 := by
      rw [chord,sqDistance_comm]
      exact hd i
    have d₃ : 1/2 ≤ chord (h.q i) (h.q j) := by
      linarith only [chord_triangle (h.shadow i) (h.q i) (h.shadow j),
        chord_triangle (h.q i) (h.q j) (h.shadow j),e₁,hd j,d₂]
    have d₄ := mul_le_mul d₂ d₃ (by norm_num) (by linarith)
    have ha : 0 < chord (h.shadow i) (h.shadow j) := by linarith
    have hb : 0 < chord (h.q i) (h.q j) := by linarith
    field_simp
    linarith only [d₁,d₄]
  have he : energy h.shadow ≤ energy h.q + ∑ _i : S, ∑ _j : S, (8/10^11:ℝ) := by
    unfold energy
    rw [←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact hp i j hij
    · simp only [if_neg hij,zero_add]; norm_num
  rw [h.energy_eq] at he
  norm_num [S] at he
  linarith only [he]

theorem band (loc : LocalPrices J) (glob : GlobalPrice J) :
    RootCover.Band (7/200) (11/50) := by
  intro p hp hl hh
  obtain ⟨r,hr,hb,⟨h⟩⟩ := registration_interval hp.1 (by norm_num) (by norm_num)
    hl hh (by norm_num)
  have hprice : comparisonU + 9/10^8 ≤ energy h.shadow :=
    price J loc glob h.unitDirection_unit hr hb
  linarith only [hprice,transfer h hb]

theorem early (loc : LocalPrices J) (glob : GlobalPrice J) :
    RootCover.Band (1/10^4) (11/50) :=
  RootCover.band_congr (RootCover.band_join Packed.band (band J loc glob)) (by norm_num) rfl

end
end Thomson.EarlyJet.Collar
#print axioms Thomson.EarlyJet.Collar.transfer
#print axioms Thomson.EarlyJet.Collar.early
