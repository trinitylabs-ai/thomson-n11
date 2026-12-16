import PriceSite
import JointSound
namespace Thomson.Radix.Small
open GridPoly Joint
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
def Normal.A (a : Normal) (m s : ℝ) :=
  readR a.a0 m + readR a.a1 m*s + readR a.a2 m*s^2 + readR a.a3 m*s^3 + readR a.a4 m*s^4
def Normal.B (a : Normal) (m s : ℝ) :=
  readR a.b0 m + readR a.b1 m*s + readR a.b2 m*s^2
def Normal.val (a : Normal) (m x y : ℝ) :=
  let s := (x+y)/2
  let v := ((x-y)/2)^2
  a.A m s + a.B m s * v + readR a.c0 m * v^2

theorem normalized {n : Normal} {l h : ℤ} (hn : n.stable l h = true)
    {m : ℝ} (hl : (l:ℝ) ≤ 10000000*m) (hu : 10000000*m < h)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 ≤ n.val m x y := by
  let s := (x+y)/2
  let v := ((x-y)/2)^2
  have hs : |s| ≤ 1 := by
    rw [abs_le] at *
    dsimp [s]; constructor <;> linarith
  have hv : 0 ≤ v := sq_nonneg _
  simp only [Normal.stable,Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,r2⟩,r3⟩,r4⟩,r5⟩,r6⟩,r7⟩,r8⟩,r9⟩,r10⟩,r11⟩ := hn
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
  push_cast at aa ab ac ad ae af ag ah ai aj ak al
  have ar := lower ref_ok (x:=s)
    (by push_cast;linarith only [(abs_le.mp hs).1])
    (by push_cast;linarith only [(abs_le.mp hs).2])
  norm_num [readR,ref,GridPoly.val] at ar
  have sm1 := small (a:=-45) (b:=4) (c:=readR n.a1 m) (by linarith only [ab]) (by linarith only [ac]) hs
  have sm3 := small (a:=284) (b:=10) (c:=readR n.a3 m) (by linarith only [ae]) (by linarith only [af])
    (show |s^3| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs)
  have g : 56 ≤ n.A m s := by
    unfold Normal.A
    linarith only [aa,ar,sm1,sm3,mul_le_mul_of_nonneg_right ad (sq_nonneg s),
      mul_le_mul_of_nonneg_right ag (show 0 ≤ s^4 by positivity)]
  have sm2 := small (a:=740) (b:=20) (c:=readR n.b1 m) (by linarith only [ai]) (by linarith only [aj]) hs
  have hg : -184 ≤ n.B m s := by
    unfold Normal.B
    linarith only [ah,sm2,mul_le_mul_of_nonneg_right ak (sq_nonneg s),sq_nonneg (2250*s+370)]
  change 0 ≤ n.A m s + n.B m s * v + readR n.c0 m * v^2
  linarith only [g,mul_le_mul_of_nonneg_right hg hv,
    mul_le_mul_of_nonneg_right al (sq_nonneg v),sq_nonneg (390*v-92)]
end
end Thomson.Radix.Small
#print axioms Thomson.Radix.Small.normalized
