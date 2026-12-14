import Deg78.Angle78
import Deg78.D7_8

/-! # Chebyshev tensor series in normalised coordinates versus `(u, v, t)` monomial lists (Claude, 2026-12-11)

A series `Σ w T_i((u - c)/r) T_j((v - c)/r) T_m((t - c')/r')` is expanded exactly into nested coefficient
lists (`P[a][b][e]` the coefficient of `u^a v^b t^e`), and so is a list of `UMono`s. The difference of the
two expansions has a coefficient sum of absolute values `abs3`, which bounds the difference of the values
for `|u|, |v|, |t| ≤ 1`. All checks are kernel computations. -/

namespace Thomson.FaceConv
open Thomson.Sem (cheb)
open Thomson.Recip (pev padd pscale pcomp chebP pev_chebP pev_padd pev_pscale pev_pcomp absB abs_pev_le)
open Thomson.Angle7 (UMono uev uev_cons)

abbrev P3 := List (List (List ℚ))

noncomputable def e2 : List (List ℚ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: q, v, t => pev p t + v * e2 q v t

noncomputable def e3 : P3 → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | p :: q, u, v, t => e2 p v t + u * e3 q u v t

def add2 : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => padd a b :: add2 p q

def add3 : P3 → P3 → P3
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add2 a b :: add3 p q

theorem e2_add2 : ∀ (p q : List (List ℚ)) (v t : ℝ), e2 (add2 p q) v t = e2 p v t + e2 q v t
  | [], q, v, t => by simp [add2, e2]
  | a :: p, [], v, t => by simp [add2, e2]
  | a :: p, b :: q, v, t => by simp only [add2, e2, pev_padd, e2_add2 p q v t]; ring

theorem e3_add3 : ∀ (p q : P3) (u v t : ℝ), e3 (add3 p q) u v t = e3 p u v t + e3 q u v t
  | [], q, u, v, t => by simp [add3, e3]
  | a :: p, [], u, v, t => by simp [add3, e3]
  | a :: p, b :: q, u, v, t => by simp only [add3, e3, e2_add2, e3_add3 p q u v t]; ring

def neg3 (p : P3) : P3 := p.map (fun q => q.map (pscale (-1)))

theorem e2_neg (q : List (List ℚ)) (v t : ℝ) : e2 (q.map (pscale (-1))) v t = -e2 q v t := by
  induction q with
  | nil => simp [e2]
  | cons a q ih => simp only [List.map_cons, e2, pev_pscale, ih]; push_cast; ring

theorem e3_neg3 (p : P3) (u v t : ℝ) : e3 (neg3 p) u v t = -e3 p u v t := by
  unfold neg3
  induction p with
  | nil => simp [e3]
  | cons a p ih => simp only [List.map_cons, e3, e2_neg, ih]; ring

/-- `A(u) B(v) C(t)` as a nested list. -/
def tens (A B C : List ℚ) : P3 := A.map (fun x => B.map (fun y => pscale (x * y) C))

theorem e2_tens (x : ℚ) (B C : List ℚ) (v t : ℝ) :
    e2 (B.map (fun y => pscale (x * y) C)) v t = x * pev B v * pev C t := by
  induction B with
  | nil => simp [e2, pev]
  | cons y B ih => simp only [List.map_cons, e2, pev_pscale, ih, pev]; push_cast; ring

theorem e3_tens (A B C : List ℚ) (u v t : ℝ) : e3 (tens A B C) u v t = pev A u * pev B v * pev C t := by
  unfold tens
  induction A with
  | nil => simp [e3, pev]
  | cons x A ih => simp only [List.map_cons, e3, e2_tens, ih, pev]; ring

/-- `T_n((x - c)/r)` as a polynomial in `x`. -/
def chebA (c r : ℚ) (n : ℕ) : List ℚ := pcomp (chebP n) [-c / r, 1 / r]

theorem pev_chebA (c r : ℚ) (n : ℕ) (x : ℝ) : pev (chebA c r n) x = cheb n ((x - c) / r) := by
  unfold chebA
  rw [pev_pcomp, ← pev_chebP n]
  congr 1
  simp only [pev]; push_cast; ring

/-- One term `w T_i(û) T_j(v̂) T_m(t̂)` (`u`, `v` normalised by `(c, r)`, `t` by `(c', r')`). -/
def termP (c r c' r' : ℚ) (t : (ℕ × ℕ × ℕ) × ℚ) : P3 :=
  tens (pscale t.2 (chebA c r t.1.1)) (chebA c r t.1.2.1) (chebA c' r' t.1.2.2)

/-- The symmetrised series `Σ w (T_i(û) T_j(v̂) + T_j(û) T_i(v̂))/2 · T_m(t̂)`. -/
def symP (c r c' r' : ℚ) (F : List ((ℕ × ℕ × ℕ) × ℚ)) : P3 :=
  F.foldr (fun t acc => add3 (add3 (termP c r c' r' ((t.1.1, t.1.2.1, t.1.2.2), t.2 / 2))
    (termP c r c' r' ((t.1.2.1, t.1.1, t.1.2.2), t.2 / 2))) acc) []

noncomputable def chev (F : List ((ℕ × ℕ × ℕ) × ℚ)) (x y z : ℝ) : ℝ :=
  (F.map (fun e => (e.2 : ℝ) * (cheb e.1.1 x * cheb e.1.2.1 y * cheb e.1.2.2 z))).sum

theorem e3_symP (c r c' r' : ℚ) (u v t : ℝ) : ∀ F : List ((ℕ × ℕ × ℕ) × ℚ),
    e3 (symP c r c' r' F) u v t =
      (chev F ((u - c) / r) ((v - c) / r) ((t - c') / r') + chev F ((v - c) / r) ((u - c) / r) ((t - c') / r')) / 2
  | [] => by simp [symP, e3, chev]
  | e :: F => by
    have ih := e3_symP c r c' r' u v t F
    simp only [symP, List.foldr_cons] at ih ⊢
    rw [e3_add3, e3_add3, ih]
    simp only [termP, e3_tens, pev_pscale, pev_chebA, chev, List.map_cons, List.sum_cons]
    push_cast; ring

/-- A monomial `c u^a v^b t^e` as a nested list. -/
def mono3 (c : ℚ) (a b e : ℕ) : P3 := List.replicate a [] ++ [List.replicate b [] ++ [List.replicate e 0 ++ [c]]]

theorem pev_mono (c : ℚ) (t : ℝ) : ∀ e : ℕ, pev (List.replicate e 0 ++ [c]) t = c * t ^ e
  | 0 => by simp [pev]
  | e + 1 => by
    rw [List.replicate_succ, List.cons_append, pev, pev_mono c t e]; push_cast; ring

theorem e2_mono (p : List ℚ) (v t : ℝ) : ∀ b : ℕ, e2 (List.replicate b [] ++ [p]) v t = v ^ b * pev p t
  | 0 => by simp [e2]
  | b + 1 => by
    rw [List.replicate_succ, List.cons_append, e2, e2_mono p v t b]; simp only [pev]; ring

theorem e3_mono' (q : List (List ℚ)) (u v t : ℝ) : ∀ a : ℕ, e3 (List.replicate a [] ++ [q]) u v t = u ^ a * e2 q v t
  | 0 => by simp [e3]
  | a + 1 => by
    rw [List.replicate_succ, List.cons_append, e3, e3_mono' q u v t a]; simp only [e2]; ring

theorem e3_mono3 (c : ℚ) (a b e : ℕ) (u v t : ℝ) : e3 (mono3 c a b e) u v t = (c : ℝ) * u ^ a * v ^ b * t ^ e := by
  unfold mono3; rw [e3_mono', e2_mono, pev_mono]; ring

def ofU (P : List UMono) : P3 := P.foldr (fun m acc => add3 (mono3 m.c m.a m.b m.e) acc) []

theorem e3_ofU (u v t : ℝ) : ∀ P : List UMono, e3 (ofU P) u v t = uev P u v t
  | [] => by simp [ofU, e3, uev]
  | m :: P => by
    have ih := e3_ofU u v t P
    simp only [ofU, List.foldr_cons] at ih ⊢
    rw [e3_add3, ih, e3_mono3, uev_cons]; rfl

/-! ## Coefficient sums -/

def abs2 : List (List ℚ) → ℚ
  | [] => 0
  | p :: q => absB p 1 + abs2 q

def abs3 : P3 → ℚ
  | [] => 0
  | p :: q => abs2 p + abs3 q

theorem absB_nonneg (h : ℚ) (h0 : 0 ≤ h) : ∀ c : List ℚ, 0 ≤ absB c h
  | [] => by simp [absB]
  | a :: c => by simp only [absB]; exact add_nonneg (abs_nonneg _) (mul_nonneg h0 (absB_nonneg h h0 c))

theorem abs2_nonneg : ∀ q : List (List ℚ), 0 ≤ abs2 q
  | [] => by simp [abs2]
  | p :: q => by simp only [abs2]; have := absB_nonneg 1 zero_le_one p; have := abs2_nonneg q; linarith

theorem abs_e2_le (v t : ℝ) (hv : |v| ≤ 1) (ht : |t| ≤ 1) : ∀ q : List (List ℚ), |e2 q v t| ≤ abs2 q
  | [] => by simp [e2, abs2]
  | p :: q => by
    have h1 := abs_pev_le p 1 t zero_le_one (by exact_mod_cast ht)
    have h2 := abs_e2_le v t hv ht q
    have h0 : (0 : ℝ) ≤ abs2 q := by exact_mod_cast abs2_nonneg q
    simp only [e2, abs2]; push_cast
    calc |pev p t + v * e2 q v t| ≤ |pev p t| + |v| * |e2 q v t| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (absB p 1 : ℝ) + 1 * (abs2 q : ℝ) := by
        have := mul_le_mul hv h2 (abs_nonneg _) zero_le_one
        linarith
      _ = _ := by ring

theorem abs_e3_le (u v t : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ht : |t| ≤ 1) : ∀ p : P3, |e3 p u v t| ≤ abs3 p
  | [] => by simp [e3, abs3]
  | q :: p => by
    have h1 := abs_e2_le v t hv ht q
    have h2 := abs_e3_le u v t hu hv ht p
    simp only [e3, abs3]; push_cast
    calc |e2 q v t + u * e3 p u v t| ≤ |e2 q v t| + |u| * |e3 p u v t| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (abs2 q : ℝ) + 1 * (abs3 p : ℝ) := by
        have := mul_le_mul hu h2 (abs_nonneg _) zero_le_one
        linarith
      _ = _ := by ring

/-- **Comparison.** If the expansions differ by coefficient mass at most `ε`, the symmetrised series and
the monomial list differ by at most `ε` on the cube. -/
theorem sym_close (c r c' r' : ℚ) (F : List ((ℕ × ℕ × ℕ) × ℚ)) (P : List UMono) (ε : ℚ)
    (hchk : abs3 (add3 (symP c r c' r' F) (neg3 (ofU P))) ≤ ε) (u v t : ℝ)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ht : |t| ≤ 1) :
    (chev F ((u - c) / r) ((v - c) / r) ((t - c') / r') + chev F ((v - c) / r) ((u - c) / r) ((t - c') / r')) / 2
      ≤ uev P u v t + ε := by
  have h := abs_e3_le u v t hu hv ht (add3 (symP c r c' r' F) (neg3 (ofU P)))
  rw [e3_add3, e3_neg3, e3_symP, e3_ofU] at h
  have hε : ((abs3 (add3 (symP c r c' r' F) (neg3 (ofU P))) : ℚ) : ℝ) ≤ ε := by exact_mod_cast hchk
  have := le_abs_self ((chev F ((u - c) / r) ((v - c) / r) ((t - c') / r') +
    chev F ((v - c) / r) ((u - c) / r) ((t - c') / r')) / 2 + -uev P u v t)
  linarith

end Thomson.FaceConv

namespace Thomson.Exact7S
open Thomson.Recip

def RD : RecipData where
  c := mkRat 4859887012405607 34359738368000000
  r := mkRat 14618579948936857 34359738368000000
  slo := mkRat 1023316363913 1099511627776
  shi := mkRat 440493941927 274877906944
  ch := [mkRat 441988254639 549755813888, mkRat 236567430981 1099511627776, mkRat 47196869955 1099511627776, mkRat 2611626705 274877906944, mkRat 303293941 137438953472, mkRat 579479335 1099511627776, mkRat 140933727 1099511627776, mkRat 34717469 1099511627776]
  Es := [mkRat 76135453219509 281474976710656, mkRat 15574130327111 281474976710656, mkRat 436464942029 35184372088832, mkRat 408705558003 140737488355328, mkRat 49066125923 70368744177664, mkRat 47917645585 281474976710656, mkRat 5919287697 140737488355328, mkRat 2950894443 281474976710656]
  cells := [([(mkRat 11141168526485 8796093022208, mkRat 2954637615181 8796093022208)], [(mkRat 11141168526485 8796093022208, mkRat 2954637615181 8796093022208)]), ([(mkRat 35700761260397 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 41610036490759 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 47519311721121 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 53428586951483 35184372088832, mkRat 2954637615181 35184372088832)], [(mkRat 1050830594262093 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 1056739869492455 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 532801891168999 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 41610036490759 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 25236974668151 17592186044416, mkRat 2954637615181 17592186044416)]), ([(mkRat 68446884905613 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 145757682656769 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 151666957887131 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 80265435366337 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 86174710596699 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 47519311721121 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 53428586951483 35184372088832, mkRat 2954637615181 35184372088832)], [(mkRat 526892615938637 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 532801891168999 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 41610036490759 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 47519311721121 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 103902536287785 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 109811811518147 70368744177664, mkRat 2954637615181 70368744177664)]), ([(mkRat 133939132196045 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 145757682656769 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 151666957887131 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 41610036490759 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 47519311721121 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 103902536287785 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 216668985421113 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 222578260651475 140737488355328, mkRat 2954637615181 140737488355328)], [(mkRat 526892615938637 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 532801891168999 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 80265435366337 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 86174710596699 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 92083985827061 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 97993261057423 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 53428586951483 35184372088832, mkRat 2954637615181 35184372088832)]), ([(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 276742177237633 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 282651452467995 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 288560727698357 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 294470002928719 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 151666957887131 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 41610036490759 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 92083985827061 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 97993261057423 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 103902536287785 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 109811811518147 70368744177664, mkRat 2954637615181 70368744177664)], [(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 157576233117493 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 163485508347855 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 169394783578217 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 175304058808579 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 47519311721121 35184372088832, mkRat 2954637615181 35184372088832), (mkRat 103902536287785 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 216668985421113 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 442201883687769 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 448111158918131 281474976710656, mkRat 2954637615181 281474976710656)]), ([(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 538711166399361 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 544620441629723 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 550529716860085 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 556438992090447 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 282651452467995 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 80265435366337 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 86174710596699 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 181213334038941 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 187122609269303 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 97993261057423 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 103902536287785 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 216668985421113 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 442201883687769 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 448111158918131 281474976710656, mkRat 2954637615181 281474976710656)], [(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 145757682656769 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 151666957887131 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 157576233117493 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 163485508347855 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 86174710596699 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 92083985827061 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 97993261057423 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 204850434960389 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 210759710190751 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 109811811518147 70368744177664, mkRat 2954637615181 70368744177664)]), ([(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 538711166399361 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 1086286245644265 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 1092195520874627 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 550529716860085 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 556438992090447 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 282651452467995 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 80265435366337 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 169394783578217 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 175304058808579 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 92083985827061 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 97993261057423 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 204850434960389 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 210759710190751 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 216668985421113 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 222578260651475 140737488355328, mkRat 2954637615181 140737488355328)], [(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 145757682656769 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 151666957887131 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 157576233117493 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 163485508347855 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 86174710596699 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 92083985827061 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 193031884499665 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 198941159730027 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 103902536287785 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 216668985421113 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 442201883687769 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 893267680221081 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 899176955451443 562949953421312, mkRat 2954637615181 562949953421312)]), ([(mkRat 526892615938637 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 532801891168999 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 1074467695183541 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 1080376970413903 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 1086286245644265 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 1092195520874627 1125899906842624, mkRat 2954637615181 1125899906842624), (mkRat 276742177237633 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 282651452467995 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 74356160135975 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 157576233117493 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 163485508347855 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 169394783578217 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 175304058808579 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 92083985827061 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 193031884499665 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 198941159730027 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 204850434960389 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 210759710190751 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 216668985421113 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 442201883687769 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 893267680221081 562949953421312, mkRat 2954637615181 562949953421312), (mkRat 899176955451443 562949953421312, mkRat 2954637615181 562949953421312)], [(mkRat 264923626776909 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 270832902007271 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 139848407426407 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 288560727698357 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 294470002928719 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 300379278159081 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 306288553389443 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 80265435366337 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 86174710596699 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 181213334038941 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 187122609269303 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 97993261057423 70368744177664, mkRat 2954637615181 70368744177664), (mkRat 204850434960389 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 210759710190751 140737488355328, mkRat 2954637615181 140737488355328), (mkRat 430383333227045 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 436292608457407 281474976710656, mkRat 2954637615181 281474976710656), (mkRat 222578260651475 140737488355328, mkRat 2954637615181 140737488355328)])]
  G := mkRat 9013217 8388608
  A := mkRat 18338897800601241 8589934592000000

theorem RD_base : RD.baseOK = true := by decide +kernel
theorem RD_one : RD.oneAll 7 = true := by decide +kernel

end Thomson.Exact7S

/-! # Degree 7 excluded (Claude, 2026-12-11)

Assembly: link cycle and outside sites of a degree-7 vertex (`exists_star7`), physical mesh facts
(`physical_of_mesh`), dot ranges (faces, caps, nonneighbor bound), face-height rows, the face-azimuth row
(`angle_row7_final` for Angle78's `P7`, transferred to the certificate series `faceP` by the exact expansion
check `face_chk`), the convex-turn rows (`turn_of_star7`), the semantic dual certificate (`main7e`) and the
energy identity (`energy_star7`). -/

namespace Thomson.Exact7S
open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang
open Thomson.StarInst Thomson.StarInst7 Thomson.StarBridge Thomson.Sem
open Thomson.FaceConv (abs3 add3 symP neg3 ofU sym_close chev)

theorem lo_ok : ∀ g < 7, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1) := by
  decide +kernel
theorem hi_ok : ∀ g < 7, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1 := by
  decide +kernel
theorem c2_okQ : c2 ≤ (6222 / 10000) ^ 2 := by decide +kernel
theorem c2_ok : (c2 : ℝ) ≤ (6222 / 10000) ^ 2 := by
  have h := (Rat.cast_le (K := ℝ)).mpr c2_okQ
  push_cast at h
  linarith

theorem RD_c0 : (sc.cst 0).1 = RD.c := by decide +kernel
theorem RD_r0 : (sc.cst 0).2.1 = RD.r := by decide +kernel
theorem RD_c2 : (sc.cst 2).1 = RD.c := by decide +kernel
theorem RD_r2 : (sc.cst 2).2.1 = RD.r := by decide +kernel
theorem RD_M : RD.c + RD.r < 1 := by decide +kernel
theorem RD_L : -1 < RD.c - RD.r := by decide +kernel
theorem RD_rows : ∀ i < cvxD.length, RD.rowOK (i + 1) (cvxD.getD i ([], 0)) = true := by decide +kernel
theorem RD_oneL : RD.oneAll cvxD.length = true := by rw [show cvxD.length = 7 from rfl]; exact RD_one

/-- The certificate's face series and Angle78's `P7` agree up to `10⁻⁷` on the cube (exact expansion). -/
theorem face_chk : abs3 (add3 (symP RD.c RD.r RD.c RD.r faceP) (neg3 (ofU Thomson.Angle7.P7))) ≤ 1 / 10 ^ 7 := by
  decide +kernel
theorem angK_okQ : 2 * (3141593 / 1000000 : ℚ) / 7 + 1907 / 1000000 + 1 / 10 ^ 7 ≤ angK := by decide +kernel
theorem angK_ok : (2 * (3141593 / 1000000) / 7 + 1907 / 1000000 + 1 / 10 ^ 7 : ℝ) ≤ angK := by
  have h := (Rat.cast_le (K := ℝ)).mpr angK_okQ
  push_cast at h
  linarith

theorem abs_dot_le {p : Configuration 11} (hs : OnUnitSphere p)
    (hcapM : ∀ j k : Fin 11, j ≠ k → Thomson.dot (p j) (p k) ≤ 283449 / 500000) {a b : Fin 11} (h : a ≠ b) :
    |Thomson.dot (p a) (p b)| ≤ 1 := by
  have h1 := dot_ge_neg_one hs a b
  have h2 := hcapM a b h
  rw [abs_le]; constructor
  · exact h1
  · linarith

set_option maxHeartbeats 4000000 in
/-- **No vertex of degree 7**, for every physical triangulated configuration with energy at most `U`. -/
theorem no_degree_seven {p : Configuration 11} (hs : OnUnitSphere p) (hn : NoCollisions p)
    {fs : List Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ 5667263 / 10000000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103 / 2)
    (hE : Thomson.energy p ≤ 40596450508190617 / 1000000000000000)
    (v : Fin 11) :
    (neighbors fs v).card ≠ 7 := by
  intro h7
  obtain ⟨c, o, hst⟩ := exists_star7 ht v h7
  have hphys := physical_of_mesh hm hs hn hcap hr hR.le
  have hcapM : ∀ j k : Fin 11, j ≠ k → Thomson.dot (p j) (p k) ≤ 283449 / 500000 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · linarith [hcap j k h]
    · have := hcap k j h
      have e : Thomson.dot (p j) (p k) = Thomson.dot (p k) (p j) := by
        simp only [Thomson.dot, Fin.sum_univ_three]; ring
      linarith
  have hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s :=
    fun n s hn hup => le_trans (Thomson.Degree9Const.cos_radius_ge hr.1 hR) (Thomson.DegreeHigh.height_ge hr hn hup)
  have hsup : ∀ g ∈ fs, support p g := hm.supports
  have hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1 := fun j =>
    nonneighbor_dot hphys (283449 / 500000) (by norm_num) (by norm_num) hcapM v (o j) (fun h => hst.ov j h.symm)
      (hst.nonnb j)
  -- the face-azimuth row
  have hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 := fun g hg =>
    Thomson.Degree9.corners_of_card3 (ht.2.all_triangles _ ((mem_F fs _).mpr ⟨g, hg, rfl⟩))
  have hoth : ∀ g ∈ fs, v ∈ faceToFinset g → faceToFinset g = {v, (Thomson.Sectors.others g v).1, (Thomson.Sectors.others g v).2} ∧
      (Thomson.Sectors.others g v).1 ≠ v ∧ (Thomson.Sectors.others g v).2 ≠ v := by
    intro g hg hvg
    have hvg' : g.1 = v ∨ g.2.1 = v ∨ g.2.2 = v := by
      simp only [faceToFinset, Finset.mem_insert, Finset.mem_singleton] at hvg; tauto
    have hrot := Thomson.Sectors.rot_others g v hvg'
    obtain ⟨d1, d2, _⟩ := Thomson.Sectors.rot_distinct hrot (hcorner g hg)
    refine ⟨?_, fun h => d1 h.symm, fun h => d2 h.symm⟩
    ext x
    rw [Thomson.Degree9.rot_mem hrot x]
    simp
  have hH : ∀ a b : Fin 11,
      Thomson.Angle7.uev Thomson.Angle7.P7 (Thomson.dot (p v) (p a)) (Thomson.dot (p v) (p b)) (Thomson.dot (p a) (p b)) =
      Thomson.Angle7.uev Thomson.Angle7.P7 (Thomson.dot (p v) (p b)) (Thomson.dot (p v) (p a)) (Thomson.dot (p b) (p a)) := by
    intro a b
    rw [Thomson.Angle7.P7_symm]
    congr 1
    simp only [Thomson.dot, Fin.sum_univ_three]; ring
  obtain ⟨hfs, hcard⟩ := facesum_link7 ht hst (fun g => Thomson.Sectors.others g v) hoth
    (fun a b => Thomson.Angle7.uev Thomson.Angle7.P7 (Thomson.dot (p v) (p a)) (Thomson.dot (p v) (p b))
      (Thomson.dot (p a) (p b))) hH
  have hrow := Thomson.AngleRows.angle_row7_final hs hm ht hcapM hr hR v
  have hrow' : ∑ g ∈ (fs.filter (fun g => CatalogDegreeTable.hasVertex g v)).toFinset,
      Thomson.Angle7.uev Thomson.Angle7.P7 (Thomson.dot (p v) (p (Thomson.Sectors.others g v).1))
        (Thomson.dot (p v) (p (Thomson.Sectors.others g v).2))
        (Thomson.dot (p (Thomson.Sectors.others g v).1) (p (Thomson.Sectors.others g v).2)) ≤
      2 * Real.pi + (((fs.filter (fun g => CatalogDegreeTable.hasVertex g v)).toFinset.card : ℕ) : ℝ) * (1907 / 1000000) :=
    hrow
  rw [hfs, hcard] at hrow'
  have hrow2 : ∑ k : Fin 7, Thomson.Angle7.uev Thomson.Angle7.P7 (Thomson.dot (p v) (p (c k)))
      (Thomson.dot (p v) (p (c (k + 1)))) (Thomson.dot (p (c k)) (p (c (k + 1)))) ≤
      2 * Real.pi + ((7 : ℕ) : ℝ) * (1907 / 1000000) := hrow'
  have hang : avg ((starOf7 p v c o).samp 2) (polyAt sc (starOf7 p v c o) faceP) ≤ angK := by
    rw [avg_link7]
    have hk : ∀ k : Fin 7, (polyAt sc (starOf7 p v c o) faceP (p (c k), p (c (k + 1))) +
        polyAt sc (starOf7 p v c o) faceP (p (c (k + 1)), p (c k))) / 2 ≤
        Thomson.Angle7.uev Thomson.Angle7.P7 (Thomson.dot (p v) (p (c k))) (Thomson.dot (p v) (p (c (k + 1))))
          (Thomson.dot (p (c k)) (p (c (k + 1)))) + 1 / 10 ^ 7 := by
      intro k
      have hvk : v ≠ c k := fun h => hst.cv k h.symm
      have hvk1 : v ≠ c (k + 1) := fun h => hst.cv _ h.symm
      have hkk : c k ≠ c (k + 1) := fun h => fin7_b k (hst.cinj h).symm
      have key := sym_close RD.c RD.r RD.c RD.r faceP Thomson.Angle7.P7 (1 / 10 ^ 7) face_chk
        (Thomson.dot (p v) (p (c k))) (Thomson.dot (p v) (p (c (k + 1)))) (Thomson.dot (p (c k)) (p (c (k + 1))))
        (abs_dot_le hs hcapM hvk) (abs_dot_le hs hcapM hvk1) (abs_dot_le hs hcapM hkk)
      have e1 : polyAt sc (starOf7 p v c o) faceP (p (c k), p (c (k + 1))) =
          chev faceP ((Thomson.dot (p v) (p (c k)) - RD.c) / RD.r) ((Thomson.dot (p v) (p (c (k + 1))) - RD.c) / RD.r)
            ((Thomson.dot (p (c k)) (p (c (k + 1))) - RD.c) / RD.r) := by
        show ev3 faceP (nx sc 0 (dot3 (p v) (p (c k)))) (nx sc 0 (dot3 (p v) (p (c (k + 1)))))
          (nx sc 2 (dot3 (p (c k)) (p (c (k + 1))))) = _
        unfold nx
        rw [RD_c0, RD_r0, RD_c2, RD_r2]
        rfl
      have e2 : polyAt sc (starOf7 p v c o) faceP (p (c (k + 1)), p (c k)) =
          chev faceP ((Thomson.dot (p v) (p (c (k + 1))) - RD.c) / RD.r) ((Thomson.dot (p v) (p (c k)) - RD.c) / RD.r)
            ((Thomson.dot (p (c k)) (p (c (k + 1))) - RD.c) / RD.r) := by
        show ev3 faceP (nx sc 0 (dot3 (p v) (p (c (k + 1))))) (nx sc 0 (dot3 (p v) (p (c k))))
          (nx sc 2 (dot3 (p (c (k + 1))) (p (c k)))) = _
        rw [dot3_comm (p (c (k + 1))) (p (c k))]
        unfold nx
        rw [RD_c0, RD_r0, RD_c2, RD_r2]
        rfl
      rw [e1, e2]
      push_cast at key ⊢
      linarith
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 7))) => hk k)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hpi := Thomson.Degree9Const.pi_hi
    have hK := angK_ok
    push_cast at hrow2 hsum
    linarith
  -- the convex-turn rows
  have hturnS := turn_of_star7 hs hsup hσ hphys.2.2.2.2.1 hcapM hnn hst sc lo_ok hi_ok RD cvxD RD_base RD_oneL
    RD_rows RD_c0 RD_r0 RD_c2 RD_r2 RD_M RD_L
  have hgeo := geo7_of_star hs hsup hσ hcapM hnn hst sc lo_ok hi_ok c2 c2_ok cvxD faceP angK hturnS hang
  have hb := main7e (starOf7 p v c o) hgeo
  rw [← energy_star7 hs hst, claim_eq, Rat.mkRat_eq_div] at hb
  push_cast at hb
  linarith

end Thomson.Exact7S

#print axioms Thomson.Exact7S.no_degree_seven
