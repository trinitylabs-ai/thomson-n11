import BatchPairFinish
import BatchPairU7
import Paid6
import Paid7
import Paid8
import Paid9
import Paid10
import Paid11
import Paid12

namespace Thomson.Radix.CapWaveDone
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6 Thomson.DelaunayHandoff
noncomputable section

structure Outstanding : Prop where
  row6F : ∀ {p : Config} {m : ℝ} {e : Edge}, Support loose p m e → 0 ≤ price (DX p e) B6Arm.tetra
  row7F : U7.Nonneg DX U7.local4
  row8F : U8.Nonneg DX U8.local4
  row8B : U8.Nonneg U8.Y U8.base
  row8T : U8.Nonneg U8.Y U8.triangle
  row8S : U8.Nonneg U8.Y U8.strong
  row9F : U9.Nonneg DX U9.local4
  row9B : U9.Nonneg U9.Y U9.base
  row9T : U9.Nonneg U9.Y U9.triangle
  row9S : U9.Nonneg U9.Y U9.strong
  row10F : U10.Nonneg DX U10.local4
  row10B : U10.Nonneg U10.Y U10.base
  row10T : U10.Nonneg U10.Y U10.triangle
  row10S : U10.Nonneg U10.Y U10.strong
  row11F : U11.Nonneg DX U11.local4
  row11B : U11.Nonneg U11.Y U11.base
  row11T : U11.Nonneg U11.Y U11.triangle
  row11S : U11.Nonneg U11.Y U11.strong
  row12F : U12.Nonneg DX U12.local4
  row12B : U12.Nonneg U12.Y U12.base
  row12T : U12.Nonneg U12.Y U12.triangle
  row12S : U12.Nonneg U12.Y U12.strong

theorem physical (h : Outstanding) : CapChain.PhysicalPrices comparisonU :=
  cap_of_signs
    ⟨Fan.Pay6.positive, h.row6F, fun u => Kron.J6Young.nonneg u⟩
    ⟨Fan.Pay7.positive, h.row7F, fun u => Kron.J7Base.nonneg u, fun u => Kron.J7Triangle.nonneg u, fun u => Kron.J7Strong.nonneg u⟩
    ⟨Fan.Pay8.positive, h.row8F, h.row8B, h.row8T, h.row8S⟩
    ⟨Fan.Pay9.positive, h.row9F, h.row9B, h.row9T, h.row9S⟩
    ⟨Fan.Pay10.positive, h.row10F, h.row10B, h.row10T, h.row10S⟩
    ⟨Fan.Pay11.positive, h.row11F, h.row11B, h.row11T, h.row11S⟩
    ⟨Fan.Pay12.positive, h.row12F, h.row12B, h.row12T, h.row12S⟩

end
end Thomson.Radix.CapWaveDone
#print axioms Thomson.Radix.CapWaveDone.physical
