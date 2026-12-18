import Interval731
import ArcBridge731
import Mathlib.Algebra.BigOperators.Fin

namespace Thomson.R731
open Finset
structure Coeff where
  a : Iv
  p : Iv
  q : Iv
structure Table where
  w : Fin 3 → Int
  rows : Fin 3 → Coeff
  gaps : Fin 11 → Coeff
def Coeff.Fits (r : Coeff) (y r₀ e f : Fin 3 → ℝ) : Prop :=
  r.a.Holds (arcDot y r₀) ∧ r.p.Holds (arcDot y e) ∧ r.q.Holds (arcDot y f)
def Table.Fits (T : Table) (R : Fin 11 → Fin 3 → ℝ) (i : Fin 11)
    (e f : Fin 3 → ℝ) (w : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ z, val (T.w z) = w z ∧ (T.rows z).Fits (V z) (R i) e f) ∧
  ∀ j, (T.gaps j).Fits (R j) (R i) e f

def sumI {n : ℕ} (f : Fin n → Int) : Int := (List.ofFn f).sum

theorem sumI_val {n : ℕ} (f : Fin n → Int) :
    val (sumI f) = ∑ i, val (f i) := by
  unfold sumI
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, val_add, Fin.sum_univ_succ, ih]

def ivU (t : Iv) := (Iv.pt scale).sub (t.mul (Iv.pt 500000000000))
def ivQ (u : Iv) := (Iv.pt 200000000000).mul u
def ivOne := Iv.pt scale
def ivCap := Iv.pt 566898000000

theorem iv_one : ivOne.Holds 1 := by norm_num [ivOne, Iv.pt,Iv.Holds,val,scale]
theorem iv_u {t : Iv} {x : ℝ} (ht : t.Holds x) : (ivU t).Holds (1-x/2) := by
  have hh : (Iv.pt 500000000000).Holds (1/2) := by norm_num [Iv.pt,Iv.Holds,val,scale]
  rw [div_eq_mul_one_div x]
  exact ivSub iv_one (ivMul ht hh)

theorem iv_q {u : Iv} {x : ℝ} (hu : u.Holds x) : (ivQ u).Holds (1/5*x) := by
  exact ivMul (by norm_num [Iv.pt,Iv.Holds,val,scale]) hu

def cGap (t g c b : Iv) (r : Coeff) : Int :=
  let u := ivU t
  let a := (u.sub (ivQ (g.mul g))).mul r.a
  let z := (ivOne.add (ivQ u)).mul (((g.mul c).mul r.p).add ((g.mul b).mul r.q))
  ((a.add z).sub ivCap).posLo

theorem gap_bound {t g c b : Iv} {x y h k : ℝ}
    (ht : t.Holds x) (hg : g.Holds y) (hc : c.Holds h) (hb : b.Holds k)
    (hs : y^2 = x*(1-x/4)) {r : Coeff} {a p q : ℝ}
    (ha : r.a.Holds a) (hp : r.p.Holds p) (hq : r.q.Holds q) :
    val (cGap t g c b r) ≤ (max 0 (arcGapForm x y h k a p q))^2 := by
  unfold arcGapForm
  dsimp only
  rw [← hs, sq y]
  have hcap : ivCap.Holds 0.566898 := by norm_num [ivCap,Iv.pt,Iv.Holds,val,scale]
  exact ivPos (ivSub (ivAdd (ivMul (ivSub (iv_u ht) (iv_q (ivMul hg hg))) ha)
    (ivMul (ivAdd iv_one (iv_q (iv_u ht))) (ivAdd (ivMul (ivMul hg hc) hp)
      (ivMul (ivMul hg hb) hq)))) hcap)

def cEta (t g c b : Iv) (r : Coeff) (w : Int) : Int :=
  let a := r.a.mul ((ivU t).sub ivOne)
  let z := (a.add (r.p.mul (g.mul c))).add (r.q.mul (g.mul b))
  w*z.squareLo / scale

theorem eta_bound {t g c b : Iv} {x y h k : ℝ}
    (ht : t.Holds x) (hg : g.Holds y) (hc : c.Holds h) (hb : b.Holds k)
    {r : Coeff} {a p q : ℝ} (ha : r.a.Holds a) (hp : r.p.Holds p) (hq : r.q.Holds q)
    {w : Int} (hw : 0 ≤ val w) :
    val (cEta t g c b r w) ≤ val w * (a*(1-x/2-1)+p*(y*h)+q*(y*k))^2 := by
  have hs := ivSquare (ivAdd (ivAdd (ivMul ha (ivSub (iv_u ht) iv_one))
    (ivMul hp (ivMul hg hc))) (ivMul hq (ivMul hg hb)))
  exact (ivFloor le_rfl).trans (mul_le_mul_of_nonneg_left hs hw)

def pPrice (i : Fin 11) (T : Table) (t g c b : Iv) : Int :=
  sumI (fun j => if j = i then 0 else cGap t g c b (T.gaps j))
def aPrice (T : Table) (t g c b : Iv) : Int :=
  sumI (fun z => cEta t g c b (T.rows z) (T.w z))

theorem arc_prices {X R : Fin 11 → Fin 3 → ℝ} {i : Fin 11}
    {e f : Fin 3 → ℝ} {w : Fin 3 → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    {T : Table} (fit : T.Fits R i e f w V) (hw : ∀ z, 0 ≤ w z) (hl : arcLDL R w V)
    {t g c b : Iv} {x y h k : ℝ}
    (ht : t.Holds x) (hg : g.Holds y) (hc : c.Holds h) (hb : b.Holds k)
    (hs : y^2 = x*(1-x/4))
    (hx : ∀ l, X i l = (1-x/2)*R i l + y*(h*e l + k*f l)) :
    val (aPrice T t g c b) ≤ frEta X R i ∧
    val (pPrice i T t g c b) ≤ ∑ j ∈ univ.erase i, (max 0 (tqGap X R i j x))^2 := by
  unfold aPrice pPrice
  rw [sumI_val, sumI_val]
  constructor
  · refine le_trans ?_ (arcEta X R i e f x y h k w V hx hl)
    unfold arcEtaForm
    dsimp only
    refine sum_le_sum fun z _ => ?_
    obtain ⟨he,ha,hp,hq⟩ := fit.1 z
    rw [← he]
    exact eta_bound ht hg hc hb ha hp hq (he.symm ▸ hw z)
  · rw [← sum_erase_add _ _ (mem_univ i), if_pos rfl, show val 0 = 0 by norm_num [val], add_zero]
    refine sum_le_sum fun j hj => ?_
    rw [if_neg (mem_erase.mp hj).1, arcGap X R i j e f x y h k hx]
    obtain ⟨ha,hp,hq⟩ := fit.2 j
    exact gap_bound ht hg hc hb hs ha hp hq
end Thomson.R731
#print axioms Thomson.R731.arc_prices
