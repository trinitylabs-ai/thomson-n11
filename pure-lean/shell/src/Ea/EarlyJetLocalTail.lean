import EarlyJetLocalClip
namespace Thomson.EarlyJet.Kro
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5600

def Tail.fee (t : Tail) := (t.upper:ℝ)/M

theorem pay_eq (t : Hints) :
    (pay t:ℝ) = (M:ℝ)^2 * (Collar.H^3*t.hi7.fee + Collar.H^4*t.hi8.fee) := by
  unfold pay H3 H4 Tail.fee Collar.H M
  push_cast
  ring

theorem return_price {y : Point} {s : Atom} {w d : ℕ} {r : ℝ} {x : ℝ}
    {k : ℤ} {l : Stencil} {v : Word} {t : Tail}
    (hp : (0:ℝ) < s.p) (he : 0 < (s.e:ℝ)) (hs : 0 ≤ r)
    (hn : y.square * (s.p:ℝ)^2 = s.e*r^2) (hd : d ≤ 8) (hl : stencilTrust d l = true)
    (hk : (0:ℝ) < k) (hv : Has w y d v ((k:ℝ)*x))
    (hb : high w d s t l v k = true) :
    0 ≤ t.fee ∧ |x| ≤ t.fee*r^d := by
  have hb₀ : (s.e:ℝ) ≤ (s.p:ℝ)^2 := by
    simp only [Atom.e,Int.cast_sub,Int.cast_pow]
    exact sub_le_self _ (sq_nonneg _)
  have hy : y.bound r := by
    apply Point.bounds hs
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [hn,mul_comm (r^2)]
    exact mul_le_mul_of_nonneg_right hb₀ (sq_nonneg r)
  simp only [high,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨hc,h₁,h₂⟩ := hb
  have upper := fact hp he h₁ h₂ hs hn hd hl
  have hu : (excess:ℝ) ≤ t.upper := by exact_mod_cast h₁
  have hq : Has w y d (((entry w l t.row).scale k).sub (v.scale M))
      ((((k*M:ℤ):ℝ))*(form y d l t.row / (M:ℝ)-x)) := by
    have hh := ((entry_spec w y t.row (Bool.and_eq_true_iff.mp hl).1).scale k).sub (hv.scale M)
    refine Eq.mp (congrArg (Has w y d _) ?_) hh
    rw [Int.cast_mul]
    have hM := Mpos
    field_simp
  have hi : (0:ℝ) < ((k*M:ℤ):ℝ) := by rw [Int.cast_mul]; exact mul_pos hk Mpos
  have err := approx hq hd hi hc hs hy
  have hM := Mpos
  refine ⟨div_nonneg ((show (0:ℝ) ≤ excess by norm_num [excess]).trans hu) hM.le,?_⟩
  let z := form y d l t.row/(M:ℝ)
  have ht : |z| ≤ (((t.upper:ℝ)-excess)*r^d)/M := by
    unfold z
    rw [abs_div,abs_of_pos hM]
    exact div_le_div_of_nonneg_right upper hM.le
  rw [abs_sub_comm] at err
  change |x-z| ≤ _ at err
  calc
    |x| = |x-z+z| := by rw [sub_add_cancel]
    _ ≤ |x-z|+|z| := abs_add_le _ _
    _ ≤ _ := (add_le_add err ht).trans (le_of_eq (by
      unfold Tail.fee excess M
      push_cast
      ring))

end
end Thomson.EarlyJet.Kro
