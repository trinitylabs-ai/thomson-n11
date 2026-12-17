import EarlyJetLocalSix
import EarlyJetKroJet
namespace Thomson.EarlyJet.Kro
open Finset Four
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

/-- Soundness of one packet on the actual interval, uniform in the radius. -/
theorem Good.signed {s : Atom} {t : Hints} {w : ℕ} {y : Point}
    (ok : Good w s t)
    {p : Raw} {f : Cubic} {r a : ℝ}
    (h : ChannelsAt s y p) (g : PricesAt s (derivatives f p.c))
    (hz : (0:ℝ) < s.z) (hp : (0:ℝ) < s.p)
    (ha : 0 ≤ a) (hae : a^2 = p.x+p.y) (hau : a^2 ≤ 1+74/10^15)
    (hr : 0 ≤ r) (hh : r ≤ 11/50) :
    charge y t - 3/10^7 ≤
      q4 (derivatives f p.c) p.dot1 p.dot2 p.dot3 p.dot4 +
      Collar.rest (f.jet (reads p.flow)) r := by
  obtain ⟨he',h₄,h₅,h₆,h₇,h₈⟩ := ok
  have he : (0:ℝ) < s.e := by exact_mod_cast he'
  have hn : y.square * (s.p:ℝ)^2 = s.e*a^2 := by
    unfold Point.square
    rw [hae,mul_add,h.x,h.z]
    ring
  have hy : y.bound 2 := by
    apply Point.bounds (by norm_num)
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [hn,mul_comm (2^2 : ℝ)]
    exact mul_le_mul
      (show (s.e:ℝ) ≤ (s.p:ℝ)^2 from by
        simp only [Atom.e,Int.cast_sub,Int.cast_pow]
        exact sub_le_self _ (sq_nonneg _))
      (by linarith only [hau]) (sq_nonneg _) (sq_nonneg _)
  have h4 := h.c4 g w
  rw [flow4] at h4
  have ee : (p.flow 0).1 = p.c := rfl
  have h5 := h.c5 g w
  have h6 := h.c6 g w
  have h7 := h.c7 g w
  have h8 := h.c8 g w
  rw [←ee, ←convolution5] at h5
  rw [←ee, ←convolution6] at h6
  rw [←ee, ←convolution7] at h7
  rw [←ee, ←convolution8] at h8
  have i7 : (0:ℝ) < ((5040*s.den 7:ℤ):ℝ) := by unfold Atom.den;push_cast;positivity
  have i8 : (0:ℝ) < ((40320*s.den 8:ℤ):ℝ) := by unfold Atom.den;push_cast;positivity
  have h7' : Has w y 7 (s.q7 w) (((5040*s.den 7:ℤ):ℝ)*f.jet (reads p.flow) 7) := by
    refine Eq.mp (congrArg (Has w y 7 _) ?_) h7
    push_cast
    ring
  have h8' : Has w y 8 (s.q8 w) (((40320*s.den 8:ℤ):ℝ)*f.jet (reads p.flow) 8) := by
    refine Eq.mp (congrArg (Has w y 8 _) ?_) h8
    push_cast
    ring
  obtain ⟨i,j⟩ := return_price hp he ha hn (by decide : 7 ≤ 8) trust7 i7 h7' (t:=t.hi7) h₇
  obtain ⟨k,l⟩ := return_price hp he ha hn (by decide : 8 ≤ 8) trust8 i8 h8' (t:=t.hi8) h₈
  exact Collar.local_lower
    (fun n => A y t n / (M:ℝ)) (fun n => B y t n / (M:ℝ)) (fun n => D y t n / (M:ℝ))
    a r _ (charge y t) _ _ _ hr hh ha hau i k j l
    (fourth he hz hn hy h4 h₄) (fifth he hz hy h5 h₅) (sixth he hz hn hy h6 h₆)

end
end Thomson.EarlyJet.Kro
