import ShellPhysicalKLGeometry
import ShellPhysicalNativePrice

/-! The 55 actual projections on one and the same archived physical chart.
The radius, pair map, and movement estimates used by the exclusion rules
are tied to the energy sum here. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem native_energy (r : ℝ) (v : Fin 19 → ℝ) :
    energy (Archive.chart r v) =
      ∑ n, Native.cost (pairDot (pick n) (project (pick n) (fun j => r*v j))) := by
  rw [← Native.edge_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← (indexing n).1,← (indexing n).2,
    sqDistance_eq_two_sub_dot (Archive.chart_unit r v _) (Archive.chart_unit r v _),
    radial_pair (valid_pick n)]
  rfl

theorem price_transfer {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    {q : Fin 55 → ℝ}
    (h : ∀ n, q n ≤ Native.cost (pairDot (pick n) (project (pick n) (fun j => r*v j)))) :
    (∑ n, q n) ≤ energy (N11Shell.shellChart r v) + 33/10^11 := by
  refine le_trans ?_ (Archive.endpoint hv hr hh hc).2.2.2
  rw [native_energy]
  exact Finset.sum_le_sum fun n _ => h n

def move (p : Entry) (v : Fin 19 → ℝ) (i : Fin 11) :=
  angle (Archive.chart 1 v i) (completed p (project p v) i)

theorem move_nonneg (p : Entry) (v : Fin 19 → ℝ) (i : Fin 11) :
    0 ≤ move p v i := Real.arccos_nonneg _

theorem spent_angles {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} (hv : lengthSq v ≤ 1)
    {c w : Fin 4 → ℝ} (hbox : ∀ a, |project p v a - c a| ≤ w a)
    {raw lower : ℝ} (hr : raw ≤ ∑ a, project p v a ^ 2)
    (hm : lower ≤ ∑ i, move p v i ^ 2) :
    lambda * raw + bill p c w + lambda * lower ≤ lengthSq v := by
  exact spent hp rfl hbox hr (hm.trans <| Finset.sum_le_sum fun i _ => movement hp hv i)

theorem anchors {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} (hv : lengthSq v ≤ 1) :
    move p v p.i = 0 ∧ move p v p.j = 0 := by
  have h := endpoint_width hp hv (c:=project p v) (w:=fun _ => 0) (by simp)
    ((speed_completion hp hv _).trans (by norm_num))
    ((speed_completion hp hv _).trans (by norm_num))
  unfold move
  exact ⟨by nlinarith only [h.1],by nlinarith only [h.2]⟩

theorem radial_sq {v : Fin 19 → ℝ} (hv : lengthSq v = 1) (r : ℝ) :
    lengthSq (fun j => r * v j) = r ^ 2 := by
  unfold lengthSq at hv ⊢
  simp only [mul_pow,← Finset.mul_sum,hv,mul_one]

theorem map_price {p : Entry} (hp : KL.valid p) {v : Fin 19 → ℝ} (hv : lengthSq v = 1)
    {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1)
    {c w : Fin 4 → ℝ} (hbox : ∀ a, |project p (fun j => r*v j) a-c a| ≤ w a)
    {raw lower : ℝ} (hl : raw ≤ ∑ a, project p (fun j => r*v j) a ^ 2)
    (hm : lower ≤ ∑ i, move p (fun j => r*v j) i ^ 2) :
    lambda * raw + bill p c w + lambda * lower ≤ r^2 := by
  have he := radial_sq hv r
  exact (spent_angles hp (he.trans_le (by nlinarith)) hbox hl hm).trans_eq he

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.anchors
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.map_price
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.native_energy
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.price_transfer
