import CapCeil.CapPoly

/-! # Empty 55° cap, part 0: Legendre series builder (Claude, 2026-12-12)

`legS x n = (P_n(x), P_{n+1}(x))` for a three-variable Chebyshev series `x`, with its value. -/

namespace Thomson.Cap55
open Thomson.Sem Thomson.Star Thomson.StarInst

def legS (x : CS3) : ℕ → CS3 × CS3
  | 0 => (one3, x)
  | n + 1 => ((legS x n).2, linN [((2 * n + 3 : ℚ) / (n + 2), mulN x (legS x n).2), (-((n + 1 : ℚ) / (n + 2)), (legS x n).1)])

/-- Legendre polynomials by Bonnet's recurrence, as pairs. -/
noncomputable def Pl (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, t)
  | n + 1 => ((Pl t n).2, ((2 * n + 3) * t * (Pl t n).2 - (n + 1) * (Pl t n).1) / (n + 2))

theorem ev3_legS (x : CS3) (a b c X : ℝ) (hx : ev3 x a b c = X) :
    ∀ n, ev3 (legS x n).1 a b c = (Pl X n).1 ∧ ev3 (legS x n).2 a b c = (Pl X n).2
  | 0 => by simp [legS, Pl, ev3_one, hx]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := ev3_legS x a b c X hx n
    refine ⟨by simp only [legS, Pl]; exact h2, ?_⟩
    simp only [legS, Pl]
    rw [ev3_linN]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_mulN, h1, h2, hx]
    push_cast
    field_simp
    ring

end Thomson.Cap55
