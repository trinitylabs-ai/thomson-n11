import FineAngle

/- A rational quadratic control for the derivative on a spherical triangle.
   Work in scaled coordinates. The two appearances of the first coordinate
   are polarised independently. No extrema are inferred from samples. -/
namespace Thomson.Graph18.Joined.Polar
open Thomson.Graph18.Fixed Thomson.Graph18.FaceMVT Real
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def hull (p q : I) : I := ⟨min p.a q.a, max p.b q.b⟩
def fac (a : ℤ) (Y : I) : I := ⟨min (a*Y.a) (a*Y.b), max (a*Y.a) (a*Y.b)⟩
def divisor (l r : ℤ) := 2*(Q*Q-l*r)
def ctl (B C l r : ℤ) (Y Z : I) : I :=
  let n := add (fac (2*Q*C-(l+r)*B) Y) (fac (2*Q*B-(l+r)*C) Z)
  ⟨down (n.a*Q) (divisor l r), up (n.b*Q) (divisor l r)⟩
def ratio (B C : ℤ) (X Y Z : I) :=
  hull (ctl B C X.a X.a Y Z) (hull (ctl B C X.a X.b Y Z) (ctl B C X.b X.b Y Z))
def valid (X : I) : Bool :=
  decide (0 < divisor X.a X.a ∧ 0 < divisor X.a X.b ∧ 0 < divisor X.b X.b)

private theorem affine {l x r a b : ℝ} (hx : l ≤ x ∧ x ≤ r)
    (hl : 0 ≤ a*l+b) (hr : 0 ≤ a*r+b) : 0 ≤ a*x+b := by
  rcases le_total 0 a with h|h
  · exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx.1 h) b)
  · exact hr.trans (add_le_add_left (mul_le_mul_of_nonpos_left hx.2 h) b)

private theorem polar {l x r a b c : ℝ} (hx : l ≤ x ∧ x ≤ r)
    (hl : 0 ≤ a+b*(l+l)+c*(l*l)) (hm : 0 ≤ a+b*(l+r)+c*(l*r))
    (hr : 0 ≤ a+b*(r+r)+c*(r*r)) : 0 ≤ a+b*(x+x)+c*(x*x) := by
  have u := affine (a:=b+c*l) (b:=a+b*l) hx (by linarith only [hl]) (by linarith only [hm])
  have v := affine (a:=b+c*r) (b:=a+b*r) hx (by linarith only [hm]) (by linarith only [hr])
  have w := affine (a:=b+c*x) (b:=a+b*x) hx (by linarith only [u]) (by linarith only [v])
  linarith only [w]

variable {X Y Z : I} {x y z : ℝ}
private theorem scaled (hx : X.ok x) : (X.a:ℝ) ≤ x*Q ∧ x*Q ≤ (X.b:ℝ) := by
  rw [qeq]; exact hx

private theorem fac_ok (k : ℤ) (hy : Y.ok y) : (fac k Y).ok (k*y) := by
  unfold I.ok Inside fac
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul,mul_assoc]
  exact span (u:=(k:ℝ)) hy

private theorem coeff (B C l r : ℤ) (hy : Y.ok y) (hz : Z.ok z)
    (hd : 0 < divisor l r) (W : I)
    (hl : W.a ≤ (ctl B C l r Y Z).a) (hu : (ctl B C l r Y Z).b ≤ W.b) :
    let t : ℝ := l + (r:ℝ)
    let D : ℝ := 2*((Q:ℝ)*Q-(l:ℝ)*r)
    let N : ℝ := (2*Q*C-t*B)*y+(2*Q*B-t*C)*z
    (W.a:ℝ)*D ≤ N*Q*Q ∧ N*Q*Q ≤ (W.b:ℝ)*D := by
  have e := scaled (add_ok (fac_ok (2*Q*C-(l+r)*B) hy) (fac_ok (2*Q*B-(l+r)*C) hz))
  have hp : (0:ℝ) < Q := by exact_mod_cast qp
  have hp' : (0:ℝ) < divisor l r := by exact_mod_cast hd
  have lhs := (mul_le_mul_of_nonneg_right (show (W.a:ℝ) ≤ (↑(ctl B C l r Y Z).a : ℝ) by exact_mod_cast hl) hp'.le)
  have rhs := (mul_le_mul_of_nonneg_right (show (↑(ctl B C l r Y Z).b:ℝ) ≤ (W.b:ℝ) by exact_mod_cast hu) hp'.le)
  simp only [ctl] at lhs rhs
  have a := lhs.trans (dp hd)
  have b := (upb hd).trans rhs
  rw [Int.cast_mul] at a b
  have out := And.intro (a.trans (mul_le_mul_of_nonneg_right e.1 hp.le))
    ((mul_le_mul_of_nonneg_right e.2 hp.le).trans b)
  simp only [divisor,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat] at out
  exact out

theorem ratio_ok (B C : ℤ) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (h : valid X = true) :
    0 < 1-x^2 ∧ (ratio B C X Y Z).ok (((B:ℝ)*(z-x*y)+(C:ℝ)*(y-x*z))/(1-x^2)) := by
  simp only [valid,decide_eq_true_eq] at h
  let W := ratio B C X Y Z
  have ll := coeff B C X.a X.a hy hz h.1 W (min_le_left _ _) (le_max_left _ _)
  have lr := coeff B C X.a X.b hy hz h.2.1 W
    (min_le_of_right_le (min_le_left _ _)) (le_max_of_le_right (le_max_left _ _))
  have rr := coeff B C X.b X.b hy hz h.2.2 W
    (min_le_of_right_le (min_le_right _ _)) (le_max_of_le_right (le_max_right _ _))
  dsimp only at ll lr rr
  have sqpos (a : ℤ) (ha : 0 < divisor a a) : (a:ℝ)^2 < (Q:ℝ)^2 := by
    have t : (0:ℝ) < divisor a a := by exact_mod_cast ha
    simp only [divisor,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at t
    linarith
  have hp : (0:ℝ) < Q := by exact_mod_cast qp
  have hx' := scaled hx
  have hxx : (x*(Q:ℝ))^2 < (Q:ℝ)^2 := by
    rcases le_total 0 (x*Q) with h0|h0
    · exact (pow_le_pow_left₀ h0 hx'.2 2).trans_lt (sqpos _ h.2.2)
    · nlinarith only [sqpos _ h.1,h0,hx'.1]
  have p : 0 < 1-x^2 := by
    apply pos_of_mul_pos_left _ (sq_nonneg (Q:ℝ))
    linarith only [hxx]
  let a := (2*(Q:ℝ)*C*y+2*(Q:ℝ)*B*z)*Q*Q
  let b := ((B:ℝ)*y+(C:ℝ)*z)*Q*Q
  have lo := polar (a:=a-2*(W.a:ℝ)*Q*Q) (b:= -b) (c:=2*(W.a:ℝ)) hx'
    (by dsimp only [a,b]; linarith only [ll.1]) (by dsimp only [a,b]; linarith only [lr.1])
    (by dsimp only [a,b]; linarith only [rr.1])
  have hi := polar (a:=2*(W.b:ℝ)*Q*Q-a) (b:=b) (c:= -2*(W.b:ℝ)) hx'
    (by dsimp only [a,b]; linarith only [ll.2]) (by dsimp only [a,b]; linarith only [lr.2])
    (by dsimp only [a,b]; linarith only [rr.2])
  dsimp only [a,b] at lo hi
  refine ⟨p,?_⟩
  change (W.a:ℝ) ≤ _ ∧ _ ≤ (W.b:ℝ)
  rw [←qeq,div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ p).mpr
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*Q*Q by positivity)
    linarith only [lo]
  · apply (div_le_iff₀ p).mpr
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*Q*Q by positivity)
    linarith only [hi]
end Thomson.Graph18.Joined.Polar
#print axioms Thomson.Graph18.Joined.Polar.ratio_ok
