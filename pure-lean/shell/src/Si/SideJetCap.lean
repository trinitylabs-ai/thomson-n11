import SideRegional
import SideJetCapInt

namespace Thomson.PackedShell.Stencil.Tilt
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

theorem opp (c s r : ℝ) (y : Fin 4 → ℝ) (t : Tree) :
    treeValue c s r y (minus t) = -treeValue c s r y t := by
  induction t with
  | tip p =>
    simp only [minus,treeValue,value,Int.cast_neg]
    ring
  | fork a b ha hb =>
    rw [minus,treeValue,ha,hb,treeValue]
    ring

theorem complement (c s r : ℝ) (y : Fin 4 → ℝ) :
    treeValue c s r y base = -4331/10000 - treeValue c s r y jet := by
  rw [base,treeValue,opp]
  unfold tail jet
  -- Only split the four sums needed to isolate the constant coefficient.
  let a := treeValue c s r y
  change value c s r ⟨0,0,0,0,-10000,0,5669,0,10000⟩ * (y 0^0*y 1^0*y 2^0*y 3^0) +
      -((a jet1 + (a jet2 + a jet3)) + ((a jet4+a jet5)+(a jet6+(a jet7+a jet8)))) =
    -4331/10000 - (((a jet0 + a jet1)+(a jet2+a jet3)) + ((a jet4+a jet5)+(a jet6+(a jet7+a jet8))))
  have z : a jet0 = c-1 := by
    norm_num [a,jet0,treeValue,value] <;> ring
  rw [z]
  norm_num [value] <;> ring

def region (p : Entry) (A : EllMetric.Mat) (h : ℕ) (u : Fin 4 → ℝ) : Prop :=
  EllMetric.form A u ≤ 1 ∧ dotMinorant p (Horizon.H h) (fun i => u i * Horizon.H h) ≤ 5669/10000

theorem nonneg (p : Entry) {A : EllMetric.Mat} {h : ℕ} (hh : 0 < h)
    (u : Fin 4 → ℝ) (hu : region p A h u) :
    0 ≤ Q p (bank h) (fun i => u i * radius) := by
  have hf := (Horizon.positive hh).ne'
  have he : (fun i => u i * radius) =
      (fun i => (u i * Horizon.H h)/Horizon.factor h) := by
    funext i
    rw [← Horizon.factor_radius]
    field_simp
  rw [he,Q,bank,Horizon.tree_scale hh,if_pos rfl,complement,Horizon.actual_jet]
  linarith only [hu.2]

theorem scope {n : Fin 55} {A : EllMetric.Mat} (ha : EllMetric.validM (pick n) A)
    {h : ℕ} (hh : 0 < h) {L : ℝ} (hL : L ≤ 1)
    (ht : (1+2/10^12)*L^2 ≤ (Horizon.H h)^2)
    (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ L) (hv : lengthSq v = 1)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Horizon.H h)^2) :
    region (pick n) A h (fun i => project (pick n) (fun j => r*v j) i / Horizon.H h) := by
  have hp : 0 < Horizon.H h := by unfold Horizon.H; positivity
  refine ⟨EllMetric.divided (valid_pick n) ha _ hp hs,?_⟩
  simp only [div_mul_cancel₀ _ hp.ne']
  have he := (Archive.endpoint hv hr (hu.trans hL) hc).2.2.1 _ _
     (show (pick n).i < (pick n).j from (valid_pick n).1).ne
  rw [radial_pair (valid_pick n)] at he
  have hproj := projection_op (valid_pick n) (fun j => r*v j)
  rw [radial_sq hv] at hproj
  have hrad : (1+2/10^12)*r^2 ≤ (Horizon.H h)^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) (by norm_num)).trans ht
  exact (dotMinorant_le (valid_pick n) hp.le (hproj.trans hrad)).trans (he.trans (by norm_num))
end
end Thomson.PackedShell.Stencil.Tilt

namespace Thomson.PackedShell.Weight.Regional
theorem compose {F : (Fin 4 → ℝ) → Prop} {b d p q a c : Bank}
    (h : Shift F b d p q) (k : Shift F p q a c) : Shift F b d a c := by
  intro v hv
  obtain ⟨w,hw,h₁⟩ := h v hv
  obtain ⟨t,ht,h₂⟩ := k w hw
  exact ⟨t,ht,fun u hu hf => (h₂ u hu hf).trans (h₁ u hu hf)⟩
end Thomson.PackedShell.Weight.Regional
#print axioms Thomson.PackedShell.Stencil.Tilt.nonneg
#print axioms Thomson.PackedShell.Stencil.Tilt.scope
#print axioms Thomson.PackedShell.Weight.Regional.compose
