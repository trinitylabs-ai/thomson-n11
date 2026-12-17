import SidePrice52
import SideExtB35
import SideExtB52
import SideExtB54
namespace Thomson.PackedShell.Stencil
theorem allSide42 : ∀ n, SideOne (21/50) n := by
  intro i
  by_cases a : i = 35
  · exact a.symm ▸ J35.pair_bound
  by_cases b : i = 52
  · exact b.symm ▸ J52.pair_bound
  by_cases c : i = 54
  · exact c.symm ▸ J54.pair_bound
  exact price52 i ((todo52 i).mpr ⟨a,b,c⟩)
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.allSide42
