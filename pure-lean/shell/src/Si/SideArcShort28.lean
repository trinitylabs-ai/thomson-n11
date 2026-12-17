import SideRailLift
import SideArcData28
import SideElCheck28
import SideJetCap
namespace Thomson.PackedShell.Rail
open Finset Thomson.DelaunayHandoff.ShellPhysical Frame33 Frame33.KL Domain Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

theorem envelopeShort {p : Entry} (hp : KL.valid p) {c b : Vec} {d s t u : Int}
    (h : feasible p c b d s t) (ha : ready p c)
    {i j k l : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hs : enough p c i j u) (ht : enough p c k l t)
    (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hv : lengthSq v = 1)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (htop : (1+2/10^12)*r^2 ≤ rH^2)
    (hslack : r^2 + saving s t ≤ rH^2 + saving u t) :
    0 ≤ affine b d (fun i => project p (fun j => r*v j) i / rH) := by
  let x := fun j => r*v j
  have hx : lengthSq x ≤ 1 := by
    rw [show lengthSq x = r ^ 2 from radial_sq hv r]
    simpa using pow_le_pow_left₀ hr hr1 2
  have hb := (Archive.endpoint hv hr hr1 hc).2.2.1
  have hcap : Cap (Archive.chart 1 x) (566898/1000000) := by
    have he : Archive.chart 1 x = Archive.chart r v := (physical_row v r).symm
    rw [he]; exact hb
  have hs0 : 0 ≤ drift u := by
    have hu : (u:ℝ) ≤ 968050 := by exact_mod_cast hs.2.1
    exact div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have ht0 : 0 ≤ drift t := by
    have hu : (t:ℝ) ≤ 968050 := by exact_mod_cast ht.2.1
    exact div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have hz := cut_four hp hx (slow hp ha) hcap hij hik hil hjk hjl hkl
    hs0 ht0 (gap hp ha hs) (gap hp ha ht)
  have hpos : 0 < rH := by unfold rH; norm_num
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
    change costPlane p (mid c) (project p x) + saving u t ≤ lengthSq x at hz
    rw [show lengthSq x = r^2 from radial_sq hv r] at hz
    change costPlane p (mid c) (project p x) + saving s t ≤ rH^2
    linarith only [hz,hslack]

end
end Thomson.PackedShell.Rail

namespace Thomson.PackedShell.Weight.E28
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 19000
set_option Elab.async false
def ctr2 : Rail.Vec := ![225699613241,-596822285476,199055585991,624246842581]
def slope2 : Rail.Vec := ![-310973336856,880171271876,-263020168223,-923956488181]
#time theorem fit2 : Rail.feasible (pick 28) ctr2 slope2 (1030480614796) 388983 513934 := by decide +kernel
#time theorem speed2 : Rail.ready (pick 28) ctr2 := by decide +kernel
#time theorem front2 : Rail.enough (pick 28) ctr2 5 7 388983 := by decide +kernel
#time theorem back2 : Rail.enough (pick 28) ctr2 2 3 513934 := by decide +kernel
theorem price2 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 28) A2.source (fun i => u i * Stencil.radius) =
      Rail.affine slope2 (1030480614796) u := by
  have b0 : slope2 0 = (-310973336856 : ℤ) := by decide
  have b1 : slope2 1 = (880171271876 : ℤ) := by decide
  have b2 : slope2 2 = (-263020168223 : ℤ) := by decide
  have b3 : slope2 3 = (-923956488181 : ℤ) := by decide
  norm_num [Stencil.Q,A2.source,A2.source0,A2.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr7 : Rail.Vec := ![-592553611765,-358850087282,-535505619902,340575621795]
def slope7 : Rail.Vec := ![816072609100,532663912161,708331738372,-500905071191]
#time theorem fit7 : Rail.feasible (pick 28) ctr7 slope7 (1232640368974) 612415 857011 := by decide +kernel
#time theorem speed7 : Rail.ready (pick 28) ctr7 := by decide +kernel
#time theorem front7 : Rail.enough (pick 28) ctr7 3 10 612415 := by decide +kernel
#time theorem back7 : Rail.enough (pick 28) ctr7 0 5 857011 := by decide +kernel
theorem price7 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 28) A7.source (fun i => u i * Stencil.radius) =
      Rail.affine slope7 (1232640368974) u := by
  have b0 : slope7 0 = (816072609100 : ℤ) := by decide
  have b1 : slope7 1 = (532663912161 : ℤ) := by decide
  have b2 : slope7 2 = (708331738372 : ℤ) := by decide
  have b3 : slope7 3 = (-500905071191 : ℤ) := by decide
  norm_num [Stencil.Q,A7.source,A7.source0,A7.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def ctr13 : Rail.Vec := ![-825390569948,494985732537,-881751115320,-644061760178]
def slope13 : Rail.Vec := ![1100419340239,-718826377864,1206528853366,964054409470]
#time theorem fit13 : Rail.feasible (pick 28) ctr13 slope13 (1613513110615) 83 223782 := by decide +kernel
#time theorem speed13 : Rail.ready (pick 28) ctr13 := by decide +kernel
#time theorem front13 : Rail.enough (pick 28) ctr13 1 5 5000 := by decide +kernel
#time theorem back13 : Rail.enough (pick 28) ctr13 3 6 223782 := by decide +kernel
theorem price13 (u : Fin 4 → ℝ) :
    Stencil.Q (pick 28) A13.source (fun i => u i * Stencil.radius) =
      Rail.affine slope13 (1613513110615) u := by
  have b0 : slope13 0 = (1100419340239 : ℤ) := by decide
  have b1 : slope13 1 = (-718826377864 : ℤ) := by decide
  have b2 : slope13 2 = (1206528853366 : ℤ) := by decide
  have b3 : slope13 3 = (964054409470 : ℤ) := by decide
  norm_num [Stencil.Q,A13.source,A13.source0,A13.source1,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,Rail.affine,Rail.mid,b0,b1,b2,b3,Fin.sum_univ_four,G] <;> ring
def envelope (u : Fin 4 → ℝ) : Prop := domain u ∧ 0 ≤ Rail.affine slope2 (1030480614796) u ∧ 0 ≤ Rail.affine slope7 (1232640368974) u ∧ 0 ≤ Rail.affine slope13 (1613513110615) u
theorem arcNonneg2 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 28) A2.source (fun i => u i * Stencil.radius) := by
  rw [price2]
  exact hu.2.1
theorem arcNonneg7 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 28) A7.source (fun i => u i * Stencil.radius) := by
  rw [price7]
  exact hu.2.2.1
theorem arcNonneg13 (u : Fin 4 → ℝ) (hu : envelope u) :
    0 ≤ Stencil.Q (pick 28) A13.source (fun i => u i * Stencil.radius) := by
  rw [price13]
  exact hu.2.2.2
theorem arcScope (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 14631/20000)
    (hv : lengthSq v = 1) (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Stencil.Horizon.H 24830280)^2) :
    envelope (fun i => project (pick 28) (fun j => r*v j) i / Stencil.Horizon.H 24830280) := by
  have hr1 : r ≤ 1 := hu.trans (by norm_num)
  have ht : (1+2/10^12)*r^2 ≤ Rail.rH^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans
      (by norm_num [Rail.rH])
  refine ⟨EllMetric.divided (valid_pick 28) compared _ (by unfold Stencil.Horizon.H; positivity) hs, ?_ , ?_ , ?_ ⟩
  · exact Rail.envelope (i:=5) (j:=7) (k:=2) (l:=3) (valid_pick 28) fit2 speed2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front2 back2 r v hr hr1 hv hc ht
  · exact Rail.envelope (i:=3) (j:=10) (k:=0) (l:=5) (valid_pick 28) fit7 speed7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front7 back7 r v hr hr1 hv hc ht
  · exact Rail.envelopeShort (i:=1) (j:=5) (k:=3) (l:=6) (valid_pick 28) fit13 speed13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      front13 back13 r v hr hr1 hv hc ht
      (by
        have bound := pow_le_pow_left₀ hr hu 2
        have cost : (14631/20000:ℝ)^2 + Rail.saving 83 223782 ≤ Rail.rH^2 + Rail.saving 5000 223782 := by
          norm_num [Rail.rH,Rail.saving,Rail.drift,Domain.lambda]
        exact (add_le_add bound le_rfl).trans cost)
end
end Thomson.PackedShell.Weight.E28
#print axioms Thomson.PackedShell.Weight.E28.arcScope
#print axioms Thomson.PackedShell.Weight.E28.arcNonneg2
#print axioms Thomson.PackedShell.Weight.E28.arcNonneg7
#print axioms Thomson.PackedShell.Weight.E28.arcNonneg13
