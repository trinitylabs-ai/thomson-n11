import ParityInputs
import ShellPhysicalTightInt

namespace Thomson.Frame33.Parity.SideExtra
open PoseData Norm
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
def v22 : List Int := [906923,1792607,-387326,129193,-2125960,373054,124273,66113,178730,1499113,-708996,320562,-442959,-86800,-513820,197289,-135692,-171156,-175911]
def poseId (s : D) : Fin 4 := ([0,2,1,3] : List (Fin 4)).getD s.val 0
def witness (s : D) := pose ⟨4+(poseId s).val, by omega⟩
def den (s : D) : Int := 2^22 * (witness s).v * change.den
def residue (s : D) (j : C) : Int :=
  v22.getD j.val 0 * delta s (change.parity j) * (witness s).v * change.den -
  2^22 * total (fun i : C => (witness s).u.getD i.val 0 * coefficient change i j)
theorem bound : ∀ s : D, 0 < (witness s).v ∧
    100000 * total (fun j => absZ (residue s j)) ≤ den s := by decide +kernel
#print axioms bound
end Thomson.Frame33.Parity.SideExtra
