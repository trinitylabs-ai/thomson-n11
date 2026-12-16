import JointData
import GridSound

/-! One uniform estimate on the symmetrized marked-triple price.
No spatial partition; the difference of the two ordinary edge dots
enters only through its square. All internal prices in nanounits. -/
namespace Thomson.GridPoly.Joint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
def readR (r : R) (m : ℝ) := val r.p m / r.d
def A (m s : ℝ) := readR a0 m + readR a1 m*s + readR a2 m*s^2 +
    readR a3 m*s^3 + readR a4 m*s^4
def B (m s : ℝ) := readR b0 m + readR b1 m*s + readR b2 m*s^2
def form (m s v : ℝ) := A m s + B m s*v + readR c0 m*v^2
def realPrice (m x y : ℝ) := form m ((x+y)/2) (((x-y)/2)^2) / 1000000000

theorem comp_val (r : R) (hd : 0 < r.d) (m : ℝ) :
    ev (comp r) (10000000*m) = readR r m := by
  rw [comp,ev_frac _ _ hd,ev_x _ (by decide)]
  norm_num [readR]

theorem lower {r : R} {c l h : Int} {ks : List Int}
    (hp : lb r c l h ks = true) {x : ℝ} (hl : (l:ℝ) ≤ 10000000*x)
    (hh : 10000000*x < (h:ℝ)) : (c:ℝ) ≤ readR r x := by
  rw [lb,Bool.and_eq_true,decide_eq_true_eq] at hp
  have ht := chain_sound _ _ _ _ hp.2 _ hl hh
  have hz : 0 ≤ ev (minus (comp r) (C c)) (10000000*x) := div_nonneg ht (den_pos _).le
  rw [ev_minus,comp_val r hp.1,ev_c _ _ (by decide),Nat.cast_one,div_one] at hz
  exact sub_nonneg.mp hz

theorem upper {r : R} {c l h : Int} {ks : List Int}
    (hp : ub r c l h ks = true) {x : ℝ} (hl : (l:ℝ) ≤ 10000000*x)
    (hh : 10000000*x < (h:ℝ)) : readR r x ≤ (c:ℝ) := by
  rw [ub,Bool.and_eq_true,decide_eq_true_eq] at hp
  have ht := chain_sound _ _ _ _ hp.2 _ hl hh
  have hz : 0 ≤ ev (minus (C c) (comp r)) (10000000*x) := div_nonneg ht (den_pos _).le
  rw [ev_minus,comp_val r hp.1,ev_c _ _ (by decide),Nat.cast_one,div_one] at hz
  exact sub_nonneg.mp hz

theorem small {a b c s : ℝ} (l : a-b ≤ c) (u : c ≤ a+b) (hs : |s| ≤ 1) :
    a*s - b ≤ c*s := by
  have hm : |c-a| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := (abs_le.mp (show |(c-a)*s| ≤ b from by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hm)).1
  linarith

theorem control {m s v : ℝ} (hl : 5667263/10000000 ≤ m) (hu : m ≤ 29/50)
    (hs : |s| ≤ 1) (hv : 0 ≤ v) :
    readR a0 m - 97 ≤ form m s v := by
  have l : ((5667263:Int):ℝ) ≤ 10000000*m := by push_cast;linarith
  have h : 10000000*m < ((5800001:Int):ℝ) := by push_cast;linarith
  have hr := lower r0_lb (x:=s)
    (by push_cast; linarith only [(abs_le.mp hs).1])
    (by push_cast; linarith only [(abs_le.mp hs).2])
  norm_num [readR,r0,val] at hr
  have h1 := lower a1_lb l h
  have h1' := upper a1_ub l h
  have h2 := lower a2_lb l h
  have h3 := lower a3_lb l h
  have h3' := upper a3_ub l h
  have h4 := lower a4_lb l h
  have k0 := lower b0_lb l h
  have k1 := lower b1_lb l h
  have k1' := upper b1_ub l h
  have k2 := lower b2_lb l h
  have j := lower c0_lb l h
  push_cast at h1 h1' h2 h3 h3' h4 k0 k1 k1' k2 j
  have x1 := small (a:=-143) (b:=1) (c:=readR a1 m) (by linarith only [h1])
    (by linarith only [h1']) hs
  have x3 := small (a:=878) (b:=2) (c:=readR a3 m) (by linarith only [h3])
    (by linarith only [h3']) (show |s^3| ≤ 1 by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hs)
  have hA : readR a0 m - 47 ≤ A m s := by
    unfold A
    linarith only [hr,x1,x3,mul_le_mul_of_nonneg_right h2 (sq_nonneg s),
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ s^4 by positivity)]
  have y1 := small (a:=2292) (b:=1) (c:=readR b1 m) (by linarith only [k1])
    (by linarith only [k1']) hs
  have hB : -498 ≤ B m s := by
    unfold B
    linarith only [k0,y1,mul_le_mul_of_nonneg_right k2 (sq_nonneg s),sq_nonneg (7261*s+1146)]
  unfold form
  linarith only [hA,mul_le_mul_of_nonneg_right hB hv,mul_le_mul_of_nonneg_right j (sq_nonneg v),
    sq_nonneg (1258*v - 249)]

theorem price {m x y : ℝ} (hl : 5667263/10000000 ≤ m) (hu : m ≤ 29/50)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (if 57/100 ≤ m then (0:ℝ) else -17515/1000000000) ≤ realPrice m x y := by
  have h := control hl hu (s:=(x+y)/2)
    (by rw [abs_le] at *; constructor <;> linarith) (sq_nonneg ((x-y)/2))
  have he : 10000000*m < ((5800001:Int):ℝ) := by push_cast;linarith
  unfold realPrice
  split
  next h1 =>
    have hh := lower a0_lbHigh (by push_cast;linarith only [h1]) he
    push_cast at hh
    linarith only [hh,h]
  next =>
    have hh := lower a0_lb (by push_cast;linarith only [hl]) he
    push_cast at hh
    linarith only [hh,h]
end
end Thomson.GridPoly.Joint
#print axioms Thomson.GridPoly.Joint.price
