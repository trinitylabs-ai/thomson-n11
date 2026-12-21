import Atom725
import Trace725
import LinkedDims725
import ApplyBill725

namespace Thomson.Label725
open G725Local
set_option Elab.async true
set_option maxHeartbeats 3600000
set_option maxRecDepth 23000
noncomputable section

def charge (fmt : G725Local.Codec) (r : Nat) (K : Kernel) : ℝ :=
  match fmt with
  | .grid => priceTrace (Pad.mat (Grid.zeros r) (Svec.phys (Grid.A r)))
      (Pad.vec (Grid.zeros r) (fun _ : Fin (Grid.n r) => (Grid.d r : ℝ) / Svec.Q)) K
  | .full => priceTrace (Pad.mat (FullGrid.zeros r) (Svec.phys (FullGrid.A r)))
      (Pad.vec (FullGrid.zeros r) (fun _ : Fin (FullGrid.n r) => (FullGrid.d r : ℝ) / Svec.Q)) K
  | .window => priceTrace (Pad.mat (Window.zeros r) (Svec.phys (Window.A r)))
      (Pad.vec (Window.zeros r) (fun _ : Fin (Window.n r) => (Window.d r : ℝ) / Svec.Q)) K

theorem charge_nonneg {fmt : G725Local.Codec} {r : Nat} (h : G725Local.good fmt r)
    (K : Kernel) (hc : Columns K) : 0 ≤ charge fmt r K := by
  cases fmt with
  | grid => exact trace_sound _ _ (show Grid.Good r from h) K hc
  | full => exact trace_sound _ _ (show FullGrid.Good r from h) K hc
  | window => exact trace_sound _ _ (show Window.Good r from h) K hc

def part (e : Entry) (m : Model) (i : Fin e.codes.length) : ℝ :=
  charge e.fmt e.codes[i] (row m (((layout e.n)[i.val]?).getD (.harmonic 1)))

theorem each_part {e : Entry} (he : e ∈ entries) {m : Model} (hm : inside m)
    (i : Fin e.codes.length) : 0 ≤ part e m i := by
  obtain ⟨a,ha,ok,_,g⟩ := placed he i.isLt
  unfold part
  rw [ha,Option.getD_some]
  exact charge_nonneg g _ (physical_columns m hm a ok)

def psd (e : Entry) (m : Model) : ℝ := ∑ i, part e m i
theorem psd_nonneg {e : Entry} (he : e ∈ entries) {m : Model} (hm : inside m) :
    0 ≤ psd e m :=
  Finset.sum_nonneg (fun i _ => each_part he hm i)

end
end Thomson.Label725
#print axioms Thomson.Label725.each_part
#print axioms Thomson.Label725.psd_nonneg
