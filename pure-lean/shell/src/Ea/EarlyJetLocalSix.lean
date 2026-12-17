import EarlyJetLocalTail
namespace Thomson.EarlyJet.Kro
open Finset
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def charge (y : Point) (t : Hints) := G y t / (M:ℝ)^2
theorem HH_eq : (HH:ℝ) = Collar.H*(M:ℝ)^2 := by
  unfold HH M Collar.H
  push_cast
  ring
theorem HH2_eq : (HH2:ℝ) = Collar.H^2*(M:ℝ)^2 := by
  unfold HH2 M Collar.H
  push_cast
  ring

theorem div_sum {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (∑ i, a i) / b = ∑ i, a i / b := by simp only [div_eq_mul_inv,sum_mul]
variable {y : Point} {s : Atom} {w : ℕ} {r : ℝ} {x : ℝ} {t : Hints}

theorem fourth (he : (0:ℝ) < s.e) (hz : (0:ℝ) < s.z)
    (hn : y.square * (s.p:ℝ)^2 = s.e*r^2) (hy : y.bound 2)
    (h4 : Has w y 4 (s.q4 w) ((s.den 4:ℝ)*(24*x))) (hb : good4 w s t = true) :
    charge y t + (∑ i, (A y t i / (M:ℝ))^2) + (∑ i, (D y t i / (M:ℝ))^2) +
      (Collar.H^3*t.hi7.fee+Collar.H^4*t.hi8.fee)*(r^2)^2 ≤ x + 1/10^7 := by
  rw [←sub_le_iff_le_add']
  have hM := Mpos
  apply clip (n:=24*s.den 4*M^2) (m:=4) (a:=m4 w s t) _ (by decide)
    (by unfold Atom.den;push_cast;positivity) hb hy
  have h₀ := (((AA_has w y t).add (DD_has w y t)).add (GG_has w y t)).scale (s.e^2)
  have h₁ := (h₀.add (((norm_spec w y).sq (by decide)).scale (s.p^4*pay t))).scale (24*s.z)
  have h₂ := h₁.sub (h4.scale (M^2))
  refine Eq.mp (congrArg (Has w y 4 (m4 w s t)) ?_) h₂
  norm_num only [charge,div_pow,←div_sum,Atom.den,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Nat.reduceDiv,pay_eq]
  field_simp
  have h₃ := congrArg (fun a : ℝ => a^2) hn
  dsimp only at h₃
  linear_combination (M:ℝ)^2*
    (Collar.H^3*t.hi7.fee + Collar.H^4*t.hi8.fee)*h₃

theorem fifth (he : (0:ℝ) < s.e) (hz : (0:ℝ) < s.z) (hy : y.bound 2)
    (h5 : Has w y 5 (s.q5 w) ((s.den 5:ℝ)*(120*x))) (hb : good5 w s t = true) :
    2 * (∑ i, (A y t i / (M:ℝ)) * (B y t i / (M:ℝ))) ≤ Collar.H*x + 1/10^7 := by
  rw [←sub_le_iff_le_add']
  have hM := Mpos
  apply clip (n:=120*s.den 5*M^2) (m:=5) (a:=m5 w s t) _ (by decide)
    (by unfold Atom.den;push_cast;positivity) hb hy
  have h₀ := ((AB_has w y t).scale (240*s.den 5)).sub (h5.scale HH)
  refine Eq.mp (congrArg (Has w y 5 (m5 w s t)) ?_) h₀
  simp only [div_mul_div_comm,←div_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,HH_eq]
  field_simp
  <;> ring

theorem sixth (he : (0:ℝ) < s.e) (hz : (0:ℝ) < s.z)
    (hn : y.square * (s.p:ℝ)^2 = s.e*r^2) (hy : y.bound 2)
    (h6 : Has w y 6 (s.q6 w) ((s.den 6:ℝ)*(720*x))) (hb : good6 w s t = true) :
    (∑ i, (B y t i / (M:ℝ))^2) - r^2*(∑ i, (D y t i / (M:ℝ))^2) ≤
      Collar.H^2*x + 1/10^7 := by
  rw [←sub_le_iff_le_add']
  have hM := Mpos
  apply clip (n:=720*s.den 6*M^2) (m:=6) (a:=m6 w s t) _ (by decide)
    (by unfold Atom.den;push_cast;positivity) hb hy
  have h₀ := ((BB_has w y t).scale s.e).sub
    (((DD_has w y t).mul (norm_spec w y) (by decide)).scale (s.p^2))
  have h₁ := (h₀.scale (720*s.z*s.e^2)).sub (h6.scale HH2)
  refine Eq.mp (congrArg (Has w y 6 (m6 w s t)) ?_) h₁
  norm_num only [div_pow,←div_sum,Atom.den,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Nat.reduceDiv,HH2_eq]
  field_simp
  linear_combination -(∑ i, D y t i ^ 2)*hn

end
end Thomson.EarlyJet.Kro
