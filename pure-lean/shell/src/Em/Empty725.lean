import Normal725

namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Normals
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Label725
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
set_option Elab.async true
noncomputable section

def hankel (l h t : ℝ) (z : Bool) : Kernel :=
  oneline (if z then wall l h t .both else 1) (fun k => t^k)
theorem hankel_good {l t h : ℝ} (hz : l ≤ t ∧ t ≤ h) (z : Bool) :
    Columns (hankel l h t z) := by
  unfold hankel oneline
  refine Columns.times ?_ (Columns.vec _)
  split
  · exact wall_sign hz _
  · exact zero_le_one

/-- A degree-three polynomial is integrated by the endpoint/midpoint
    rule exactly. The two extremal signs also apply for negative heights. -/
def sample (s t : ℝ) : Kernel := oneline (1+s*t) (fun j => t^j)
def supportK (l h s : ℝ) : Kernel :=
  fun i j => ((h-l)/6)*(sample s l i j + 4*sample s ((l+h)/2) i j + sample s h i j)
def integ (l h s : ℝ) (m : ℕ) :=
  (h^(m+1)-l^(m+1))/((m:ℝ)+1) + s*(h^(m+2)-l^(m+2))/((m:ℝ)+2)
theorem formula (l h s : ℝ) (i j : Fin 2) :
    supportK l h s i.val j.val = integ l h s (i.val+j.val) := by
  fin_cases i <;> fin_cases j <;> norm_num [supportK,sample,oneline,integ] <;> ring

theorem sample_good {s t : ℝ} (h : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    Columns (sample s t) := by
  unfold sample oneline
  refine Columns.times ?_ (Columns.vec _)
  linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hs.1),
    mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hs.2)]

theorem support_good {l h s : ℝ} (hl : -1 ≤ l) (hu : h ≤ 1) (e : l ≤ h)
    (hs : -1 ≤ s ∧ s ≤ 1) : Columns (supportK l h s) := by
  have u := sample_good ⟨hl,e.trans hu⟩ hs
  have v := sample_good ⟨hl.trans e,hu⟩ hs
  have w : -1 ≤ (l+h)/2 ∧ (l+h)/2 ≤ 1 := by constructor <;> linarith only [hl,hu,e]
  exact ((u.plus ((sample_good w hs).times (show (0:ℝ) ≤ 4 by norm_num))).plus v).times
    (div_nonneg (sub_nonneg.mpr e) (by norm_num))

variable {x : Configuration 11} {n : ℕ → Dir}
theorem empty_good (hx : physical x Face725) (hf : fit x n) (k : ℕ) (hk : k < 18)
    (i : Fin 11) {s : ℝ} (hs : -1 ≤ s ∧ s ≤ 1) :
    Columns (supportK (dot (n k) (x i)) (ht x n k) s) :=
  support_good (sn_range hx hf k hk i).1 ((ht_upper hx hf k hk).trans (by norm_num [hmax]))
    ((hf k).2.2.2.2 i) hs

theorem product_cap (hx : physical x Face725) {i j k l : Fin 11} (ij : i < j) (kl : k < l)
    {m : ℝ} (hm : 5667263/10000000 ≤ m) :
    0 ≤ m^2-m*dot (x i) (x j)-m*dot (x k) (x l)+dot (x i) (x j)*dot (x k) (x l) := by
  have h := hx.2.2.2.2.2.1
  have r := mul_nonneg (sub_nonneg.mpr ((h i j ij).trans hm))
    (sub_nonneg.mpr ((h k l kl).trans hm))
  linarith only [r]
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Normals
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.formula
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.empty_good
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.hankel_good
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Normals.product_cap
