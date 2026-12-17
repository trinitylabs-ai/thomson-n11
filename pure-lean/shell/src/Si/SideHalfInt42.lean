import ParityInputs
import ShellPhysicalTightInt

namespace Thomson.Frame33.Parity.SideHalf
open PoseData Norm
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
def v22 : List Int := [1447245,375243,16718,-38328,1114392,-105436,57685,-14757,27665,-1349385,63752,-90032,-19872,-2546,599549,-25677,-105909,-15396,-40295]
def poseId (s : D) : Fin 4 := ([0,3,1,2] : List (Fin 4)).getD s.val 0
def witness (s : D) := pose ⟨(poseId s).val, by omega⟩
def den (s : D) : Int := 2^22 * (witness s).v * change.den
def residue (s : D) (j : C) : Int :=
  v22.getD j.val 0 * delta s (change.parity j) * (witness s).v * change.den -
  2^22 * total (fun i : C => (witness s).u.getD i.val 0 * coefficient change i j)
theorem bound : ∀ s : D, 0 < (witness s).v ∧
    100000 * total (fun j => absZ (residue s j)) ≤ den s := by decide +kernel
theorem windows : ∀ k : Fin 5, ∀ j : Fin 4,
    let t := tightCost ⟨4*k.val + j.val, by omega⟩
    0 ≤ t ∧ (34 + 2*(k.val : Int)) * (t + 10^8) * 100 ≤ 42 * 41 * 10^13 := by
  decide +kernel
#print axioms bound
#print axioms windows
end Thomson.Frame33.Parity.SideHalf
