import SideRailFees

namespace Thomson.PackedShell.Rail
open Finset Thomson.DelaunayHandoff.ShellPhysical Frame33 Frame33.KL Domain Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

def affine (b : Vec) (d : Int) (u : Fin 4 → ℝ) := (d:ℝ)/G + ∑ i, mid b i*u i
theorem recenter (p : Entry) (c b : Vec) (d s t : Int) (u : Fin 4 → ℝ) :
    2*rH^2 * affine b d u =
    (fixedPart p c d s t + ∑ i, slope p c b i*u i) +
      (rH^2 - (costPlane p (mid c) (fun i => u i*rH) + saving s t)) := by
  have h (i : Fin 4) : slope p c b i*u i =
      (2*rH^2)*(mid b i*u i) + (2*(u i*rH)-mid c i)*axisK p c i + mid c i*axisK p c i := by
    unfold slope
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum]
  unfold affine fixedPart costPlane Domain.price axisK
  ring

theorem apply_fee {p : Entry} (hp : KL.valid p) {c b : Vec} {d s t : Int} (h : feasible p c b d s t)
    {u : Fin 4 → ℝ} (hu : ∀ i, |u i| ≤ 1)
    (hc : costPlane p (mid c) (fun i => u i*rH) + saving s t ≤ rH^2) :
    0 ≤ affine b d u := by
  have he := recenter p c b d s t u
  apply nonneg_of_mul_nonneg_right _ (by unfold rH; positivity : 0 < 2*rH^2)
  rw [he]
  exact add_nonneg (fund hp h hu) (sub_nonneg.mpr hc)

theorem envelope {p : Entry} (hp : KL.valid p) {c b : Vec} {d s t : Int}
    (h : feasible p c b d s t) (ha : ready p c)
    {i j k l : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hs : enough p c i j s) (ht : enough p c k l t)
    (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hv : lengthSq v = 1)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (htop : (1+2/10^12)*r^2 ≤ rH^2) :
    0 ≤ affine b d (fun i => project p (fun j => r*v j) i / rH) := by
  let x := fun j => r*v j
  have hx : lengthSq x ≤ 1 := by
    rw [show lengthSq x = r ^ 2 from radial_sq hv r]
    simpa using pow_le_pow_left₀ hr hr1 2
  have hb := (Archive.endpoint hv hr hr1 hc).2.2.1
  have hcap : Cap (Archive.chart 1 x) (566898/1000000) := by
    have he : Archive.chart 1 x = Archive.chart r v := (physical_row v r).symm
    rw [he]; exact hb
  have hs0 : 0 ≤ drift s := by
    have hu : (s:ℝ) ≤ 968050 := by exact_mod_cast hs.2.1
    exact div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have ht0 : 0 ≤ drift t := by
    have hu : (t:ℝ) ≤ 968050 := by exact_mod_cast ht.2.1
    exact div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have hz := cut_four hp hx (slow hp ha) hcap hij hik hil hjk hjl hkl
    hs0 ht0 (gap hp ha hs) (gap hp ha ht)
  have hpos : 0 < rH := by unfold rH; norm_num
  have hrh : lengthSq x ≤ rH^2 := by
    rw [show lengthSq x = r ^ 2 from radial_sq hv r]
    linarith only [htop,sq_nonneg r]
  refine apply_fee hp h ?_ ?_
  · intro a
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,one_mul]
    apply le_of_sq_le_sq _ hpos.le
    rw [sq_abs]
    have hm := projection_op hp (fun j => r*v j)
    rw [radial_sq hv] at hm
    exact (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => project p (fun j => r*v j) i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ a)).trans (hm.trans htop)
  · simp only [div_mul_cancel₀ _ hpos.ne']
    exact hz.trans hrh

end
end Thomson.PackedShell.Rail
#print axioms Thomson.PackedShell.Rail.envelope
