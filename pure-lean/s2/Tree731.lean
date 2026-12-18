import ArcBounds731
import ArcInput731
import Scalar731
namespace Thomson.R731
open Finset
set_option maxHeartbeats 1000000

inductive Branch where
  | T (mid : Int) (l r : Branch)
  | V (mid : Int) (l r : Branch)
  | leaf (g c b : Iv) (m d : Int)
def Iv.left (a : Iv) (n : Int) : Iv := ⟨a.lo,n⟩
def Iv.right (a : Iv) (n : Int) : Iv := ⟨n,a.hi⟩
theorem ivCover {a : Iv} {x : ℝ} (h : a.Holds x) (n : Int) :
    (a.left n).Holds x ∨ (a.right n).Holds x := by
  rcases le_total x (val n) with hx|hx
  · exact .inl ⟨h.1,hx⟩
  exact .inr ⟨hx,h.2⟩

def Branch.ok (i : Fin 11) (q : Fin 4) (a : Table) (t v : Iv) : Branch → Bool
  | .T n l r => l.ok i q a (t.left n) v && r.ok i q a (t.right n) v
  | .V n l r => l.ok i q a t (v.left n) && r.ok i q a t (v.right n)
  | .leaf g c b m d =>
      arcOK q t v g c b && scalarOK t.lo t.hi m d (aPrice a t g c b)
        (if d ≤ m then 0 else pPrice i a t g c b)

def Geo (x y : ℝ) : Prop :=
    ∀ u w : ℝ, x ≤ u → u ≤ 523/1000 → u ≤ w → w ≤ 2*u →
      (u+u^2/12+u^3/80)+((w-u)+(w-u)^2/12+(w-u)^3/80) <
      ((1170599/1600000:ℝ)-7/10^15)^2 → w ≤ y

theorem branch_sound {X R : Fin 11 → Fin 3 → ℝ} {i : Fin 11}
    {e f : Fin 3 → ℝ} {w : Fin 3 → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    {a : Table} (fit : a.Fits R i e f w V) (hw : ∀ z, 0 ≤ w z) (hl : arcLDL R w V)
    {x y : ℝ} {q : Fin 4}
    (hx : ∀ k, X i k = (1-x/2)*R i k +
      Real.sqrt (x*(1-x/4))*(turnC q y*e k + turnS q y*f k))
    (hx1 : 0.37 ≤ x) (hx2 : x ≤ 0.47) (hd : frD X R ≤ 3)
    (htq : tqTorque x + (∑ j ∈ univ.erase i, (max 0 (tqGap X R i j x))^2) ≤ frD X R)
    (hgeo : Geo x (frD X R)) (tree : Branch)
    {t v : Iv} (ht : t.Holds x) (hv : v.Holds y) (ok : tree.ok i q a t v = true) :
    frF (frD X R) (frEta X R i) ≤ 13.81545 := by
  induction tree generalizing t v with
  | T n l r ih il =>
    rw [Branch.ok,Bool.and_eq_true] at ok
    rcases ivCover ht n with h|h
    · exact ih h hv ok.1
    · exact il h hv ok.2
  | V n l r ih il =>
    rw [Branch.ok,Bool.and_eq_true] at ok
    rcases ivCover hv n with h|h
    · exact ih ht h ok.1
    · exact il ht h ok.2
  | leaf g c b m d =>
    rw [Branch.ok,Bool.and_eq_true] at ok
    obtain ⟨hg,hc,hb⟩ := arcOK_sound ok.1 ht hv
    have hs := Real.sq_sqrt (mul_nonneg (by linarith only [hx1] : 0 ≤ x)
      (show 0 ≤ 1-x/4 by linarith only [hx2]))
    obtain ⟨he,hp⟩ := arc_prices fit hw hl ht hg hc hb hs hx
    refine scalarOK_sound ok.2 ht.1 ht.2 hd he ?_ htq hgeo
    split
    · rw [show val 0 = 0 by norm_num [val]]
      exact sum_nonneg fun _ _ => sq_nonneg _
    exact hp
def allT : Iv := ⟨370000000000,470000000000⟩
def allV : Iv := ⟨0,1000000000000⟩
end Thomson.R731
#print axioms Thomson.R731.branch_sound
