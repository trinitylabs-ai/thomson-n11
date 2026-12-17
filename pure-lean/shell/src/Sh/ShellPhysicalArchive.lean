import ShellPhysicalArchiveInt
import ShellPhysicalNative

/-! Root chart used by the outer shell. Its horizontal columns come
directly from the exact sitewise tangent projection. Keep the normalization
of every center an actual square root and apply a single uniform price to
the difference from the other chart. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Archive
open Frame33 Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def raw (i : Fin 11) (k : Fin 3) : ℝ := (ArchiveData.C i k:ℝ)/ArchiveData.D i
def P (i : Fin 11) (k : Fin 3) := raw i k / speed (raw i)
def V (i : Fin 11) (k : Fin 3) (j : Fin 19) : ℝ :=
  (ArchiveData.V i k j:ℝ)/ArchiveData.D i
def tangent (v : Fin 19 → ℝ) (i : Fin 11) (k : Fin 3) : ℝ := ∑ j, V i k j * v j
def chart (r : ℝ) (v : Fin 19 → ℝ) : Configuration 11 :=
  fun i => expRow (P i) (fun k => r * tangent v i k)

theorem dpos (i : Fin 11) : 0 < (ArchiveData.D i:ℝ) := by
  exact_mod_cast (ArchiveData.all_valid i).1

theorem center_raw (i : Fin 11) (k : Fin 3) :
    |raw i k - N11Shell.P i k| ≤ 3/10^16 := by
  rw [← Link.chart_center]
  have he := Native.measured (x:=ArchiveData.C i k) (y:=(atRow i k).c)
    (a:=3) (b:=10^16) (dpos i) (Link.positive' i k) (by norm_num)
    ((ArchiveData.all_valid i).2.2.1 k)
  simpa only [raw,Link.C,Int.cast_pow,Int.cast_ofNat] using he

theorem column_change (i : Fin 11) (k : Fin 3) (j : Fin 19) :
    |V i k j - Link.T (i,k) j| ≤ 3/10^14 := by
  have he := Native.measured (x:=ArchiveData.V i k j) (y:=(atRow i k).a.getD j.val 0)
    (a:=3) (b:=10^14) (dpos i) (Link.positive' i k) (by norm_num)
    ((ArchiveData.all_valid i).2.2.2 k j)
  simpa only [V,Link.T,Link.row,Int.cast_pow,Int.cast_ofNat] using he

theorem raw_length (i : Fin 11) : |speed (raw i) - 1| ≤ 6/10^16 := by
  have hh := (speed_sub _ _).trans (chord_le (by norm_num) (center_raw i))
  rw [show speed (N11Shell.P i) = 1 by rw [speed,N11Shell.P_unit i,Real.sqrt_one]] at hh
  exact hh.trans (by norm_num)

theorem raw_pos (i : Fin 11) : 0 < speed (raw i) := by
  linarith only [(abs_le.mp (raw_length i)).1]

theorem P_unit : OnUnitSphere P := by
  intro i
  simp only [P,div_pow,← Finset.sum_div]
  have he : ∑ k, raw i k ^ 2 = speed (raw i) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [he]
  exact div_self (sq_pos_of_pos (raw_pos i)).ne'

theorem raw_chord (i : Fin 11) : chord (raw i) (P i) ≤ 6/10^16 := by
  have hs (k : Fin 3) : raw i k - P i k = (speed (raw i) - 1) * P i k := by
    rw [sub_mul,P,mul_div_cancel₀ _ (raw_pos i).ne',one_mul]
  have he : chord (raw i) (P i) ^ 2 = |speed (raw i) - 1| ^ 2 := by
    rw [chord_sq,sqDistance,sq_abs]
    simp only [hs,mul_pow,← Finset.mul_sum,P_unit i,mul_one]
  exact (le_of_sq_le_sq he.le (abs_nonneg _)).trans (raw_length i)

theorem center_change (i : Fin 11) : chord (N11Shell.P i) (P i) ≤ 12/10^16 := by
  have h := chord_le (by norm_num) (center_raw i)
  rw [chord,sqDistance_comm] at h
  exact (chord_triangle _ _ _).trans ((add_le_add h (raw_chord i)).trans (by norm_num))

theorem orth_column (i : Fin 11) (j : Fin 19) : ∑ k, P i k * V i k j = 0 := by
  have he : ∑ k, raw i k * V i k j = 0 := by
    simp only [raw,V,div_mul_div_comm,← Finset.sum_div,← Int.cast_mul,← Link.sum_cast]
    rw [(ArchiveData.all_valid i).2.1 j,Int.cast_zero,zero_div]
  simp only [P,div_mul_eq_mul_div,← Finset.sum_div,he,zero_div]

theorem orth (r : ℝ) (v : Fin 19 → ℝ) (i : Fin 11) :
    dot (P i) (fun k => r*tangent v i k) = 0 := by
  have he : ∑ k, P i k * (r*tangent v i k) = ∑ k, ∑ j, (P i k * V i k j) * (r*v j) := by
    simp only [tangent,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [dot,he,Finset.sum_comm]
  simp only [← Finset.sum_mul,orth_column,zero_mul,Finset.sum_const_zero]

theorem chart_unit (r : ℝ) (v : Fin 19 → ℝ) : OnUnitSphere (chart r v) :=
  fun i => Native.exp_unit (P_unit i) (orth r v i)

theorem motion_change {v : Fin 19 → ℝ} (hv : lengthSq v = 1) (i : Fin 11) (k : Fin 3) :
    |N11Shell.tang v i k - tangent v i k| ≤ 15/10^14 := by
  rw [← Link.tang_eq,Frame.push,tangent,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, (3 / 10^14) * |v j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sub_mul,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (column_change i k j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum];linarith only [Native.l1 hv]

theorem chart_chord {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1) (i : Fin 11) :
    chord (N11Shell.shellChart r v i) (chart r v i) ≤ 2/10^12 := by
  rw [← archive_exp v hr i,Link.chart_center,chart]
  refine (exp_chord _ _ _ _ (P_unit i)).trans ?_
  have hs : ∀ k, |(fun k => r*N11Shell.tang v i k) k -
      (fun k => r*tangent v i k) k| ≤ 15/10^14 := by
    intro k
    rw [← mul_sub,abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (motion_change hv i k)
  have hm := chord_le (by norm_num) hs
  linarith only [center_change i,hm]

theorem dot_change {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1) (i j : Fin 11) :
    |dot (N11Shell.shellChart r v i) (N11Shell.shellChart r v j) -
      dot (chart r v i) (chart r v j)| ≤ 4 / 10^12 := by
  have h1 := (Native.dot_stable _ _ _ (N11Shell.shellChart_unit r v j)).trans
    (chart_chord hv hr hh i)
  have h2 := (Native.dot_stable _ _ _ (chart_unit r v i)).trans
    (chart_chord hv hr hh j)
  rw [dot_comm _ (chart r v i),dot_comm (chart r v j)] at h2
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by norm_num))

theorem cap_change {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1) {m : ℝ} (hc : Cap (N11Shell.shellChart r v) m) :
    Cap (chart r v) (m + 4/10^12) := by
  intro i j hij
  linarith only [(abs_le.mp (dot_change hv hr hh i j)).1,hc i j hij]

theorem endpoint {v : Fin 19 → ℝ} (hv : lengthSq v = 1) {r : ℝ}
    (hr : 0 ≤ r) (hh : r ≤ 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000)) :
    OnUnitSphere (chart r v) ∧ NoCollisions (chart r v) ∧
    Cap (chart r v) (566898/1000000) ∧
    energy (chart r v) ≤ energy (N11Shell.shellChart r v)+33/10^11 := by
  have hcap : Cap (chart r v) (566898/1000000) :=
    fun i j hij => (cap_change hv hr hh hc i j hij).trans (by norm_num)
  refine ⟨chart_unit _ _,Literal.no_collision_under_cap (chart_unit _ _) hcap
    (by norm_num),hcap,?_⟩
  have hd : ∀ i j, i < j →
      92/100 ≤ chord (N11Shell.shellChart r v i) (N11Shell.shellChart r v j) := by
    intro i j hij
    rw [chord,sqDistance_eq_two_sub_dot
        (N11Shell.shellChart_unit r v i) (N11Shell.shellChart_unit r v j)]
    exact Real.le_sqrt_of_sq_le (by linarith only [hc i j hij.ne])
  exact (energy_price (by norm_num) (by norm_num) (chart_chord hv hr hh) hd).trans
    (add_le_add le_rfl (by norm_num))

end
end Thomson.DelaunayHandoff.ShellPhysical.Archive
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Archive.chart_unit
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Archive.dot_change
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Archive.endpoint
