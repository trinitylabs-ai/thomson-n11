import EarlyJetLocalSum
import EarlyJetCollar
namespace Thomson.EarlyJet.Kro
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500

theorem tol_le (n : ℤ) (hn : (0:ℝ) < n) :
    649*(tol n:ℝ) ≤ (n:ℝ)/10^9 := by
  have h₁ : 0 ≤ n/10^12 := Int.ediv_nonneg (by exact_mod_cast hn.le) (by decide)
  have h₂ : (10:ℝ)^12 * (tol n:ℝ) ≤ n := by
    have hh : (10:ℤ)^12*(n/10^12) ≤ n := by
      linarith only [Int.emod_add_mul_ediv n (10^12), Int.emod_nonneg n (show (10:ℤ)^12 ≠ 0 by decide)]
    unfold tol
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h₁]
    exact_mod_cast hh
  linarith

theorem approx {m w : ℕ} {a : Word} {x : ℝ} {y : Point} {n : ℤ}
    (h : Has w y m a ((n:ℝ)*x)) (hm : m ≤ 8)
    (hp : (0:ℝ) < n) (hb : bounded w 649 a (tol n) = true)
    {s : ℝ} (hs : 0 ≤ s) (hy : y.bound s) :
    |x| ≤ s^m / 10^9 := by
  have ha := h.approx hm hb hs hy
  rw [abs_mul,abs_of_pos hp] at ha
  have tt := ha.trans (mul_le_mul_of_nonneg_right (tol_le n hp) (pow_nonneg hs m))
  rw [div_mul_eq_mul_div,mul_div_assoc] at tt
  exact le_of_mul_le_mul_left tt hp

theorem clip {m w : ℕ} {a : Word} {x : ℝ} {y : Point} {n : ℤ}
    (h : Has w y m a ((n:ℝ)*x)) (hm : m ≤ 6)
    (hp : (0:ℝ) < n) (hb : bounded w 649 a (tol n) = true)
    (hy : y.bound 2) :
    x ≤ 1/10^7 := by
  have ht := approx h (by omega) hp hb (by norm_num) hy
  exact (le_abs_self _).trans (ht.trans (le_trans
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
      (by norm_num)) (by norm_num)))

theorem Mpos : 0 < (M:ℝ) := by norm_num [M]
theorem fact {s : Atom} {t : Tail} {d : ℕ} {l : Stencil}
    (hp : (0:ℝ) < s.p) (_he : 0 < (s.e:ℝ))
    (h₀ : excess ≤ t.upper)
    (h₁ : norm l t.row * s.e^d ≤ (t.upper-excess)^2*40320*(s.p^2)^d)
    {a : ℝ} {y : Point}
    (hs : 0 ≤ a) (hn : y.square * (s.p:ℝ)^2 = s.e*a^2)
    (hd : d ≤ 8) (hl : stencilTrust d l = true) :
    |form y d l t.row| ≤ ((t.upper:ℝ)-excess)*a^d := by
  have hu : (excess:ℝ) ≤ t.upper := by exact_mod_cast h₀
  obtain ⟨h,ht⟩ := cauchy y hd hl t.row
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hs _))
  rw [sq_abs]
  refine ht.trans ?_
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos hp 2) d)
  rw [mul_assoc,←mul_pow,hn,mul_pow,←pow_mul,mul_pow,←pow_mul,mul_comm d]
  have hq : (norm l t.row:ℝ)*(s.e:ℝ)^d ≤
      ((t.upper:ℝ)-excess)^2*40320*((s.p:ℝ)^2)^d := by exact_mod_cast h₁
  linarith only [mul_le_mul_of_nonneg_right hq (pow_nonneg hs (2*d))]

end
end Thomson.EarlyJet.Kro
