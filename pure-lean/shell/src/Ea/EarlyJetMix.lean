import EarlyJetStencil
import EarlyJetSeries
import Mathlib.Tactic.Linarith
namespace Thomson.EarlyJet.Kro
noncomputable section
set_option maxHeartbeats 800000

theorem addCosts {p q a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : p^2 ≤ a*b) (hq : q^2 ≤ c*d) :
    (p+q)^2 ≤ (a+c)*(b+d) := by
  have h : 2*p*q ≤ a*d + b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul hp hq (sq_nonneg _) (mul_nonneg ha hb),sq_nonneg (a*d-b*c)]
  linarith only [h,hp,hq]

def termPay (m a : ℤ) := (40320*a^2 + m-1)/m
theorem sufficient (m a : ℤ) (hm : 0 < m) :
    40320*a^2 ≤ termPay m a * m := by
  have h₁ := Int.emod_add_ediv (40320*a^2 + m-1) m
  have h₂ := Int.emod_lt_of_pos (40320*a^2 + m-1) hm
  unfold termPay
  linarith only [h₁,h₂]

theorem priceMul {a m : ℤ} (hm : 0 < m) (x : ℝ) :
    0 ≤ (termPay m a:ℝ)/40320 ∧
    ((a:ℝ)*x)^2 ≤ ((termPay m a:ℝ)/40320)*((m:ℝ)*x^2) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h : 40320*(a:ℝ)^2 ≤ (termPay m a:ℝ)*m := by exact_mod_cast sufficient m a hm
  have h₁ := nonneg_of_mul_nonneg_left (le_trans (by positivity) h) hp
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

def eval (v : ℕ → ℝ) (l : Stencil) (z : List ℤ) :=
  (l.zip z).foldr (fun h r => r + h.2 * v h.1.idx) 0
def mass (v : ℕ → ℝ) (l : Stencil) :=
  l.foldr (fun h r => r + (h.mul:ℝ) * (v h.idx)^2) 0

theorem terms {l : Stencil} {d : ℕ} (v : ℕ → ℝ) (z : List ℤ)
    (h : support d l = true) :
    0 ≤ (norm l z:ℝ)/40320 ∧ 0 ≤ mass v l ∧
      (eval v l z)^2 ≤ ((norm l z:ℝ)/40320)*mass v l := by
  induction l generalizing z with
  | nil => simp [norm,mass,eval]
  | cons t l ih =>
    have hh : 0 < t.mul ∧ support d l = true := by
      simp only [support,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.1.2,h.2⟩
    have hm : 0 ≤ (t.mul:ℝ)*v t.idx^2 :=
      mul_nonneg (by exact_mod_cast hh.1.le) (sq_nonneg _)
    cases z with
    | nil =>
      have hz := (ih [] hh.2).2.1
      have hw : 0 ≤ mass v (t::l) := add_nonneg hz hm
      simpa [norm,eval] using hw
    | cons a z =>
      obtain ⟨hn,hv,hq⟩ := ih z hh.2
      obtain ⟨hc,hp⟩ := priceMul (a:=a) hh.1 (v t.idx)
      have hs : mass v (t::l) = mass v l + (t.mul:ℝ)*v t.idx^2 := rfl
      have hw : eval v (t::l) (a::z) = eval v l z + (a:ℝ)*v t.idx := by
        simp only [eval,List.zip_cons_cons,List.foldr_cons]
      have he : norm (t::l) (a::z) = norm l z + termPay t.mul a := by
        simp only [norm,List.zip_cons_cons,List.foldr_cons,termPay]
      rw [hs,hw,he,Int.cast_add,add_div]
      exact ⟨add_nonneg hn hc,add_nonneg hv hm,addCosts hn hv hc hm hq hp⟩

end
end Thomson.EarlyJet.Kro
