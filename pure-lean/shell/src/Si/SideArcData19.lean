import SideElS19
namespace Thomson.PackedShell.Weight.E19.A7
open Convolution Stencil
def source0 : Tree := (.tip ⟨0,0,0,0,0,0,1079280178533,0,1099511627776⟩)

def source1 : Tree := (.fork (.fork (.tip ⟨0,0,1,0,0,0,179452277983,0,203409661952⟩)
 (.tip ⟨0,0,0,1,0,0,(-81870099793),0,116234092544⟩)
) (.fork (.tip ⟨0,1,0,0,0,0,573692636735,0,813638647808⟩)
 (.tip ⟨1,0,0,0,0,0,52078265965,0,58117046272⟩)
))
def source : Tree := (.fork source0 source1)
def reg : Ends := ⟨((1079280178533 + (717809111932 <<< 166)) + ((573692636735 + (729095723510 <<< 1464120)) <<< 73206)) <<< 0,
573090698551 <<< 3486,
((1079280178533 + (717809111932 <<< 166)) + ((573692636735 + (729095723510 <<< 1464120)) <<< 73206)) <<< 0,
573090698551 <<< 3486⟩
theorem good : valid reg = true := by decide +kernel
end Thomson.PackedShell.Weight.E19.A7
#print axioms Thomson.PackedShell.Weight.E19.A7.good
namespace Thomson.PackedShell.Weight.E19.A13
open Convolution Stencil
def source0 : Tree := (.tip ⟨0,0,0,0,0,0,371490793455,0,274877906944⟩)

def source1 : Tree := (.fork (.fork (.tip ⟨0,0,1,0,0,0,77250475345,0,58117046272⟩)
 (.tip ⟨0,0,0,1,0,0,795120350383,0,813638647808⟩)
) (.fork (.tip ⟨0,1,0,0,0,0,(-530994700693),0,813638647808⟩)
 (.tip ⟨1,0,0,0,0,0,422512748521,0,406819323904⟩)
))
def source : Tree := (.fork source0 source1)
def reg : Ends := ⟨((1485963173820 + (1081506654830 <<< 166)) + ((795120350383 + (845025497042 <<< 1533840)) <<< 3486)) <<< 0,
530994700693 <<< 73206,
((1485963173820 + (1081506654830 <<< 166)) + ((795120350383 + (845025497042 <<< 1533840)) <<< 3486)) <<< 0,
530994700693 <<< 73206⟩
theorem good : valid reg = true := by decide +kernel
end Thomson.PackedShell.Weight.E19.A13
#print axioms Thomson.PackedShell.Weight.E19.A13.good
