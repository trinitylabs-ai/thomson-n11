import EarlyJetDomainInt
import ShellPhysicalKLSeal

/-! The box midpoint, support penalty, and radius all use the same physical
units.  The Q40 comparison below needs neither an energy nor a cap hypothesis. -/
namespace Thomson.PackedShell.Gate
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
open Finset
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def inside (lo hi : BoxEnd) (x : Axis → ℝ) :=
  ∀ i, (lo i : ℝ) ≤ 2^40 * x i ∧ 2^40 * x i ≤ (hi i : ℝ)

def realVec (c : BoxEnd) (i : Axis) : ℝ := (c i:ℝ) / (2*G)
def areaLo (s : ℤ) : ℝ := (s:ℝ) / (4*(G:ℝ)^2)
def costLo (b : ℤ) : ℝ := (b:ℝ) / (4*(G:ℝ)^3)

theorem four_eq (f : BoxEnd) : (four f:ℝ) = ∑ i, (f i:ℝ) := by
  rw [Fin.sum_univ_four]; simp only [four,Int.cast_add]

theorem vector_scaled (c : BoxEnd) (i : Axis) :
    (c i:ℝ) = 2*G * realVec c i := by
  rw [realVec, mul_div_cancel₀ _ (mul_pos (by norm_num) posG).ne']

theorem inside_box {lo hi : BoxEnd} {x : Axis → ℝ} (hb : inside lo hi x) (i : Axis) :
    |x i - realVec (ctr lo hi) i| ≤ realVec (wid lo hi) i := by
  obtain ⟨a,b⟩ := hb i
  norm_num [realVec,G,ctr,wid] at *
  exact abs_le.mpr ⟨by linarith only [a], by linarith only [b]⟩

theorem inside_area {lo hi : BoxEnd} {x : Axis → ℝ} (hb : inside lo hi x) :
    areaLo (raw lo hi) ≤ ∑ i, x i ^ 2 := by
  rw [areaLo,raw,Int.cast_mul,Int.cast_ofNat,four_eq,div_le_iff₀ (by have := posG; positivity)]
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨a,b⟩ := hb i
  have hn : 0 ≤ (near (lo i) (hi i):ℝ) := by
    rw [near,Int.cast_max,Int.cast_zero]; exact le_max_left _ _
  have hu : (near (lo i) (hi i):ℝ) ≤ G * |x i| := by
    rw [near,Int.cast_max,Int.cast_max,Int.cast_zero,Int.cast_neg]
    refine max_le (mul_nonneg posG.le (abs_nonneg _)) (max_le ?_ ?_)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) posG.le)
      simpa only [show (G:ℝ) = 2^40 by norm_num [G]] using a
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_abs _) posG.le)
      rw [mul_neg,neg_le_neg_iff]
      simpa only [show (G:ℝ) = 2^40 by norm_num [G]] using b
  have he := pow_le_pow_left₀ hn hu 2
  rw [mul_pow,sq_abs] at he
  rw [Int.cast_pow]
  linarith only [he]

theorem prod_limits {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) (u : ℝ) :
    min (l*u) (h*u) ≤ x*u ∧ x*u ≤ max (l*u) (h*u) := by
  by_cases hu : 0 ≤ u
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hl hu),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hh hu)⟩
  · have hu' := le_of_not_ge hu
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hh hu'),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hl hu')⟩

theorem row_price {p : Entry} (hp : KL.valid p) (c : BoxEnd) (i : Axis) :
    (rowLo p c i:ℝ) ≤ 2*(G:ℝ)^2 * line p (realVec c) i ∧
    2*(G:ℝ)^2 * line p (realVec c) i ≤ (rowHi p c i:ℝ) := by
  have key (j : Axis) :
      min ((loZ (kBin p i j):ℝ) * c j) ((hiZ (kBin p i j):ℝ) * c j)
          ≤ 2*(G:ℝ)^2 * (dm p i j * realVec c j) ∧
      2*(G:ℝ)^2 * (dm p i j * realVec c j)
          ≤ max ((loZ (kBin p i j):ℝ) * c j) ((hiZ (kBin p i j):ℝ) * c j) := by
    obtain ⟨hl,hu⟩ := K_bounds hp i j
    rw [show 2*(G:ℝ)^2 * (dm p i j * realVec c j) = dm p i j*G*c j by
      rw [vector_scaled c j];ring]
    exact prod_limits ((div_le_iff₀ posG).mp hl) ((le_div_iff₀ posG).mp hu) (c j)
  rw [rowLo,rowHi,four_eq,four_eq,line,mul_sum]
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul]
  exact ⟨sum_le_sum fun j _ => (key j).1,sum_le_sum fun j _ => (key j).2⟩

theorem projection_cost {p : Entry} (hp : KL.valid p) (c w : BoxEnd)
    (hw : ∀ i, (0:ℝ) ≤ realVec w i) :
    costLo (projCost p c w) ≤ bill p (realVec c) (realVec w) := by
  rw [costLo,div_le_iff₀' (by have := posG; positivity),projCost,four_eq,bill,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hl,hu⟩ := row_price hp c i
  have hy := (prod_limits hl hu (c i:ℝ)).1
  have hm : |2*(G:ℝ)^2 * line p (realVec c) i| ≤ max (-(rowLo p c i:ℝ)) (rowHi p c i:ℝ) := by
    rw [abs_le];exact ⟨(neg_le.mpr <| le_max_left _ _).trans hl,hu.trans (le_max_right _ _)⟩
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2*G^2 by positivity)] at hm
  have hw' : 0 ≤ (w i:ℝ) := by
    rw [vector_scaled]; exact mul_nonneg (mul_nonneg (by norm_num) posG.le) (hw i)
  have hx := mul_le_mul_of_nonneg_right hm hw'
  simp only [Int.cast_sub,Int.cast_min,Int.cast_mul,Int.cast_neg,Int.cast_max,Int.cast_ofNat]
  rw [vector_scaled c i] at hy
  rw [vector_scaled w i] at hx
  rw [vector_scaled c i,vector_scaled w i]
  linarith only [hy,hx]

theorem tooFar_reject {s b : Int} {R : Nat}
    (h : tooFar R s b = true)
    (hp : lambda * areaLo s + costLo b ≤ ((R:ℝ) / 10^12)^2) : False := by
  rw [tooFar,decide_eq_true_eq] at h
  have hh : (4:ℝ) * G^3 * L * (R:ℝ)^2 < (((L:ℝ)-1)*G*s + L*b) * 10^24 := by
    exact_mod_cast h
  norm_num [G,L,lambda,areaLo,costLo] at hh hp
  linarith only [hh,hp]

theorem reject {v : Fin 19 → ℝ} {r : ℝ} {n : Fin 55}
    {R : Nat} {lo hi : BoxEnd}
    (hv : lengthSq v = 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hu : r ≤ (R:ℝ)/10^12)
    (_hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hb : ∀ i, (lo i:ℝ) ≤ 2^40 * project (pick n) (fun j => r*v j) i ∧
        2^40 * project (pick n) (fun j => r*v j) i ≤ (hi i:ℝ))
    (hp : checked n R lo hi = true) : False := by
  let x := project (pick n) (fun j => r*v j)
  have h : inside lo hi x := hb
  have hm : 0 ≤ ∑ i, move (pick n) (fun j => r*v j) i ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have ht := inside_area h
  have hs := pow_le_pow_left₀ hr hu 2
  have hd (c w : Axis → ℝ) (hw : ∀ i, |x i-c i| ≤ w i) :
      lambda * areaLo (raw lo hi) + bill (pick n) c w ≤ ((R:ℝ) / 10^12)^2 := by
    have hg := map_price (valid_pick n) hv hr hr1 hw ht hm
    rw [mul_zero,add_zero] at hg
    exact hg.trans hs
  rw [checked,Bool.or_eq_true] at hp
  rcases hp with hp|hp
  · refine tooFar_reject hp ?_
    simpa [costLo,bill,line] using hd (fun _ => 0) (fun i => |x i|) (by simp)
  · refine tooFar_reject hp ?_
    have hiw := inside_box h
    exact le_trans (add_le_add_right (projection_cost (valid_pick n) _ _
      (fun i => (abs_nonneg _).trans (hiw i))) _) (hd _ _ hiw)
end
end Thomson.PackedShell.Gate
#print axioms Thomson.PackedShell.Gate.reject
