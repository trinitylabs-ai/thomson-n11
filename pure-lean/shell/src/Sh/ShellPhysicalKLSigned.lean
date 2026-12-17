import ShellPhysicalKLFirst
import ShellPhysicalArchive

/-! An exact scaled-square comparison. No inverse of an interval matrix,
sqrt approximation, or assumption of positivity of off-diagonal terms
is needed to check a single Q40 endpoint. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def signSq (x : ℝ) := x * |x|

theorem sign_mono {x y : ℝ} (h : signSq x ≤ signSq y) : x ≤ y := by
  unfold signSq at h
  by_contra! hxy
  rcases le_total 0 y with hy|hy
  · have hx := hy.trans hxy.le
    rw [abs_of_nonneg hx,abs_of_nonneg hy] at h
    linarith only [h,mul_pos (sub_pos.mpr hxy) (show 0 < x+y by linarith only [hy,hxy])]
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx,abs_of_nonpos hy] at h
    linarith only [h,mul_pos (sub_pos.mpr hxy) (show 0 < -(x+y) by linarith only [hx,hxy])]
  rw [abs_of_nonneg hx,abs_of_nonpos hy] at h
  nlinarith only [h,sq_pos_of_pos (sub_pos.mpr hxy),sq_nonneg (x+y)]

theorem signed_sqrt (x : Int) {y : Int} (hy : 0 ≤ (y:ℝ)) :
    signSq ((x:ℝ) * Real.sqrt y) = (signed x:ℝ)*y := by
  simp only [signSq,signed,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    Int.cast_mul,Nat.cast_natAbs,Int.cast_abs,Int.cast_id]
  rw [show (x:ℝ) * Real.sqrt y * (|(x:ℝ)| * Real.sqrt y) =
      (x:ℝ) * |(x:ℝ)| * Real.sqrt y ^ 2 by ring, Real.sq_sqrt hy]

theorem compareZ {x y u w : Int} (hu : 0 ≤ (u:ℝ)) (hw : 0 ≤ (w:ℝ))
    (h : signed x*u ≤ signed y*w) : (x:ℝ)*Real.sqrt u ≤ (y:ℝ)*Real.sqrt w := by
  apply sign_mono
  rw [signed_sqrt x hu,signed_sqrt y hw]
  exact_mod_cast h

def bounds (t : Int) (x : ℝ) : Prop := (loZ t:ℝ)/G ≤ x ∧ x ≤ (hiZ t:ℝ)/G
def radical (x z u w : Int) : ℝ := (x:ℝ)*Real.sqrt u / ((z:ℝ)*Real.sqrt w)
def offset (b m : Int) : ℝ := (m:ℝ) / ((b:ℝ)*G)

theorem posG : 0 < (G:ℝ) := by norm_num [G]
theorem posL : 0 < (L:ℝ) := by norm_num [L]

theorem match_bin {x z u w b m t : Int} (hz : 0 < (z:ℝ)) (hu : 0 < (u:ℝ))
    (hw : 0 < (w:ℝ)) (hb : 0 < (b:ℝ)) (h : encl x z u w b m t) :
    bounds t (radical x z u w - offset b m) := by
  have h1 := compareZ hw.le hu.le h.1
  have h2 := compareZ hu.le hw.le h.2
  have h3 (l : Int) : (l:ℝ)/G + offset b m = ((m+l*b:Int):ℝ)/((b:ℝ)*G) := by
    rw [offset,Int.cast_add,Int.cast_mul]
    have hg := posG
    field_simp
    ring
  unfold bounds radical
  rw [le_sub_iff_add_le,sub_le_iff_le_add,h3,h3]
  rw [div_le_div_iff₀ (mul_pos hb posG) (mul_pos hz (Real.sqrt_pos.2 hw)),
      div_le_div_iff₀ (mul_pos hz (Real.sqrt_pos.2 hw)) (mul_pos hb posG)]
  simp only [Int.cast_mul] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

theorem N_pos (i : Fin 11) : 0 < (N i : ℝ) := by
  exact_mod_cast (centers i 0).1

theorem N_sum (i : Fin 11) : (N i:ℝ) = ∑ k, (ArchiveData.C i k:ℝ)^2 := by
  simp only [N,rawDot,Link.sum_cast,Int.cast_mul,sq]

theorem raw_speed (i : Fin 11) :
    Transfer.speed (Archive.raw i) = Real.sqrt (N i) / (ArchiveData.D i:ℝ) := by
  simp only [Transfer.speed,Archive.raw,div_pow,← Finset.sum_div,← N_sum]
  rw [Real.sqrt_div (N_pos i).le,Real.sqrt_sq (Archive.dpos i).le]

theorem center_formula (i : Fin 11) (k : Fin 3) :
    Archive.P i k = (ArchiveData.C i k:ℝ) / Real.sqrt (N i) := by
  rw [Archive.P,raw_speed,Archive.raw]
  have hp := Archive.dpos i
  have hs := Real.sqrt_pos.mpr (N_pos i)
  field_simp

theorem center_bounds (i : Fin 11) (k : Fin 3) : bounds (cBin i k) (Archive.P i k) := by
  have h := match_bin (by norm_num) (by norm_num) (N_pos i) (by norm_num) (centers i k).2
  rw [center_formula]
  simpa only [radical,offset,Int.cast_zero,Int.cast_one,Real.sqrt_one,mul_one,one_mul,
    zero_div,sub_zero] using h

def scale (p : Entry) (a : Fin 4) := Real.sqrt (nW p a) / Real.sqrt (dW p a)
def K (p : Entry) (a b : Fin 4) := (H p a b:ℝ)/p.z * scale p a * scale p b
def lift (p : Entry) (i : Fin 11) (k : Fin 3) (a : Fin 4) :=
  (liftZ p i k a:ℝ)/((ArchiveData.D i:ℝ)*p.z)*scale p a
def lambda : ℝ := 9999999999 / 10000000000

theorem Z_pos {p : Entry} (hp : valid p) : 0 < (p.z:ℝ) := by exact_mod_cast hp.2.1
theorem area_pos {p : Entry} (hp : valid p) : 0 < (KL.area p.i p.j : ℝ) := by
  exact_mod_cast hp.2.2.1
theorem nW_pos {p : Entry} (hp : valid p) (a : Fin 4) : 0 < (nW p a:ℝ) := by
  rw [nW,Int.cast_mul,Int.cast_pow]
  exact mul_pos (area_pos hp) (sq_pos_of_pos (Archive.dpos _))
theorem dW_pos (p : Entry) (a : Fin 4) : 0 < (dW p a:ℝ) := by
  unfold dW
  split
  · exact N_pos _
  · norm_num
theorem scale_pos {p : Entry} (hp : valid p) (a : Fin 4) : 0 < scale p a :=
  div_pos (Real.sqrt_pos.mpr (nW_pos hp a)) (Real.sqrt_pos.mpr (dW_pos _ _))

theorem K_bounds {p : Entry} (hp : valid p) (a b : Fin 4) :
    bounds (kBin p a b) (K p a b - if a = b then lambda else 0) := by
  have hn : 0 < ((nW p a*nW p b:Int):ℝ) := by
    rw [Int.cast_mul]; exact mul_pos (nW_pos hp a) (nW_pos hp b)
  have hd : 0 < ((dW p a*dW p b:Int):ℝ) := by
    rw [Int.cast_mul]; exact mul_pos (dW_pos _ _) (dW_pos _ _)
  have h := match_bin (Z_pos hp) hn hd posL (hp.2.2.2.2.1 a b)
  have he : radical (H p a b) p.z (nW p a * nW p b) (dW p a * dW p b) = K p a b := by
    rw [radical,K,scale,scale,Int.cast_mul,Int.cast_mul,Real.sqrt_mul (nW_pos hp a).le,
        Real.sqrt_mul (dW_pos _ _).le]
    ring
  rw [he] at h
  by_cases hab : a=b
  · rw [if_pos hab] at h ⊢
    rwa [show lambda = offset L ((L-1)*G) by norm_num [offset,lambda,L,G]]
  · rw [if_neg hab] at h ⊢
    simpa only [offset,Int.cast_zero,zero_div] using h

theorem lift_bounds {p : Entry} (hp : valid p) (i : Fin 11) (k : Fin 3) (a : Fin 4) :
    bounds (lBin p i k a) (lift p i k a) := by
  have hz : 0 < ((ArchiveData.D i * p.z:Int):ℝ) := by
    rw [Int.cast_mul];exact mul_pos (Archive.dpos i) (Z_pos hp)
  have h := match_bin hz (nW_pos hp a) (dW_pos p a) (by norm_num) (hp.2.2.2.2.2 i k a)
  have he : radical (liftZ p i k a) (ArchiveData.D i*p.z) (nW p a) (dW p a) = lift p i k a := by
    rw [radical,Int.cast_mul,lift,scale]
    ring
  simpa only [he,offset,Int.cast_zero,zero_div,sub_zero] using h

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.center_bounds
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.K_bounds
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.lift_bounds
