import Sign725
/- All estimates concern the actual common choice of supporting normals.
   Bounds on two normals are conditional on both containing the same edge. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
open Thomson.Graph18 Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
set_option Elab.async true
noncomputable section
namespace Normals
def plusD (a b : Dir) : Dir := fun i => a i + b i
theorem sumL (a b c : Dir) : dot (plusD a b) c = dot a c + dot b c := by
  simp only [dot,plusD,add_mul,Finset.sum_add_distrib]
theorem sumR (a b c : Dir) : dot a (plusD b c) = dot a b + dot a c := by
  simp only [dot,plusD,mul_add,Finset.sum_add_distrib]
theorem schwarz (a b : Dir) : dot a b ^ 2 ≤ dot a a * dot b b := by
  simpa only [dot,← sq] using (sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3)) a b)

def ht (p : Configuration 11) (n : ℕ → Dir) (k : ℕ) :=
  dot (n k) (p (face k).1)
def hmin : ℝ := 4097402686345430361301984735742983578572331697785102359265429982 / 2^212
def hmax : ℝ := 84333/100000

theorem hmin_sq : 0 < hmin ∧ normalFloor ≤ hmin^2 := by
  norm_num [hmin,normalFloor]
theorem hi_sq : (1+2*(5667263/10000000 : ℝ))/3 < hmax^2 ∧
    hmax^2 ≤ (1+2*(283449/500000 : ℝ))/3 := by norm_num [hmax]

variable {x : Configuration 11} {n : ℕ → Dir}
theorem ht_lower (hx : physical x Face725) (hf : fit x n) (k : ℕ) :
    hmin ≤ ht x n k := by
  obtain ⟨r,hr,hr'⟩ := hx.2.2.2.2.2.2
  exact (sharp_cos hr.1 hr').trans (DegreeHigh.height_ge hr (hf k).1 (hf k).2.2.2.2)

theorem ht_upper (hx : physical x Face725) (hf : fit x n) (k : ℕ) (hk : k < 18) :
    ht x n k ≤ hmax := by
  let i := (face k).1
  let j := (face k).2.1
  let l := (face k).2.2
  have h := sorted k hk
  have a : i < j := h.1
  have b : j < l := h.2
  have co := hx.2.2.2.2.2.1
  have c := schwarz (n k) (plusD (plusD (x i) (x j)) (x l))
  simp only [sumR,sumL,(hf k).1,Sectors.unit_dot hx.1 i,Sectors.unit_dot hx.1 j,
    Sectors.unit_dot hx.1 l,Thomson.dot_comm (x j) (x i),Thomson.dot_comm (x l) (x i),
    Thomson.dot_comm (x l) (x j)] at c
  have eq1 : dot (n k) (x j) = dot (n k) (x i) := (hf k).2.2.1
  have eq2 : dot (n k) (x l) = dot (n k) (x i) := (hf k).2.2.2.1
  rw [eq1,eq2] at c
  change dot (n k) (x i) ≤ hmax
  by_contra! hb
  have pos : 0 < hmax := by norm_num [hmax]
  have sqb := mul_self_lt_mul_self pos.le hb
  linarith only [c,co i j a,co j l b,co i l (a.trans b),sqb,hi_sq.1]

theorem sn_range (hx : physical x Face725) (hf : fit x n) (k : ℕ) (hk : k < 18) (i : Fin 11) :
    -1 ≤ dot (n k) (x i) ∧ dot (n k) (x i) ≤ hmax := by
  have u : ∑ a, n k a ^ 2 = 1 := by simpa only [dot,sq] using (hf k).1
  exact ⟨(Thomson.dot_bounds u (hx.1 i)).1, ((hf k).2.2.2.2 i).trans (ht_upper hx hf k hk)⟩

theorem shared_edge (hx : physical x Face725) (hf : fit x n) (k l : ℕ) (i j : Fin 11)
    (ki : dot (n k) (x i) = ht x n k) (kj : dot (n k) (x j) = ht x n k)
    (li : dot (n l) (x i) = ht x n l) (lj : dot (n l) (x j) = ht x n l)
    {u : ℝ} (hu : dot (x i) (x j) ≤ u) (hu' : -1 < u) :
    4*normalFloor/(1+u)-1 ≤ dot (n k) (n l) := by
  have z := schwarz (plusD (n k) (n l)) (plusD (x i) (x j))
  simp only [sumR,sumL,ki,kj,li,lj,(hf k).1,(hf l).1,
    Sectors.unit_dot hx.1 i,Sectors.unit_dot hx.1 j,
    Thomson.dot_comm (x j) (x i),Thomson.dot_comm (n l) (n k)] at z
  have r : (4*hmin)^2 ≤ (ht x n k + ht x n l + (ht x n k + ht x n l))^2 := by
    apply pow_le_pow_left₀ (by linarith only [hmin_sq.1])
    linarith only [ht_lower hx hf k,ht_lower hx hf l]
  have dot0 : -1 ≤ dot (n k) (n l) := by
    have u1 (f : ℕ) : ∑ a, n f a ^ 2 = 1 := by simpa only [dot,sq] using (hf f).1
    exact (Thomson.dot_bounds (u1 k) (u1 l)).1
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith only [hu'] : 0 < 1+u)]
  have corr := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+dot (n k) (n l) by linarith only [dot0])
  linarith only [hmin_sq.2,r,z,corr]
end Normals
end
end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.ht_upper
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.shared_edge
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.sn_range
