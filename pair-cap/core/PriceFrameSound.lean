import PriceFrame
import PriceSiteBound
namespace Thomson.Radix.Small
open GridPoly Joint
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem floorQuadratic {c b a x : ℝ} (hc : 0 < c) (hp : b^2 ≤ 4*c*a) :
    0 ≤ a + b*x + c*x^2 := by
  apply (mul_nonneg_iff_of_pos_left (show (0:ℝ) < 4*c by positivity)).mp
  linarith only [hp,sq_nonneg (b + 2*c*x)]

theorem framed {a : Frame} {n : Normal} {l h : ℤ} {ks js : List ℤ}
    (hn : a.pass n l h ks js = true)
    {m : ℝ} (hl : (l:ℝ) ≤ 10000000*m) (hu : 10000000*m < h)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 ≤ n.val m x y := by
  let s := (x+y)/2
  let v := ((x-y)/2)^2
  have hs : |s| ≤ 1 := by
    rw [abs_le] at *
    dsimp [s]; constructor <;> linarith
  have hv : 0 ≤ v := sq_nonneg _
  simp only [Frame.pass,Bool.and_eq_true,decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,r2⟩,r3⟩,r4⟩,r5⟩,r6⟩,r7⟩,r8⟩,r9⟩,r10⟩,r11⟩,rr⟩,t,c,bt,bc⟩ := hn
  have aa := lower r0 hl hu
  have ab := lower r1 hl hu
  have ac := upper r2 hl hu
  have ad := lower r3 hl hu
  have ae := lower r4 hl hu
  have af := upper r5 hl hu
  have ag := lower r6 hl hu
  have ah := lower r7 hl hu
  have ai := lower r8 hl hu
  have aj := upper r9 hl hu
  have ak := lower r10 hl hu
  have al := lower r11 hl hu
  push_cast at ab ac ae af ai aj
  have ar := lower rr (x:=s)
    (by push_cast;linarith only [(abs_le.mp hs).1])
    (by push_cast;linarith only [(abs_le.mp hs).2])
  norm_num [readR,Frame.ref,GridPoly.val] at ar
  have sm1 := small ab ac hs
  have sm3 := small ae af (show |s^3| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs)
  have g : (a.A : ℝ) ≤ n.A m s := by
    unfold Normal.A
    linarith only [aa,ar,sm1,sm3,mul_le_mul_of_nonneg_right ad (sq_nonneg s),
      mul_le_mul_of_nonneg_right ag (show 0 ≤ s^4 by positivity)]
  have sm2 := small ai aj hs
  have qa := floorQuadratic (x:=s) (b:=a.t1) (c:=a.t2) (a:= (a.t0:ℝ)-a.f1-a.B)
    (by exact_mod_cast t) (by exact_mod_cast bt)
  have hg : (a.B : ℝ) ≤ n.B m s := by
    unfold Normal.B
    linarith only [ah,sm2,mul_le_mul_of_nonneg_right ak (sq_nonneg s),qa]
  have qb := floorQuadratic (x:=v) (b:=a.B) (c:=a.c) (a:=a.A)
    (by exact_mod_cast c) (by exact_mod_cast bc)
  change 0 ≤ n.A m s + n.B m s * v + readR n.c0 m * v^2
  linarith only [g,mul_le_mul_of_nonneg_right hg hv,
    mul_le_mul_of_nonneg_right al (sq_nonneg v),qb]
end
end Thomson.Radix.Small
#print axioms Thomson.Radix.Small.framed
