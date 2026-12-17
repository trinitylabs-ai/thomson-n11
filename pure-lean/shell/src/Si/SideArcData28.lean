import SideElS28
namespace Thomson.PackedShell.Weight.E28.A2
open Convolution Stencil
def source0 : Tree := (.tip ⟨0,0,0,0,0,0,257620153699,0,274877906944⟩)

def source1 : Tree := (.fork (.fork (.tip ⟨0,0,1,0,0,0,(-263020168223),0,813638647808⟩)
 (.tip ⟨0,0,0,1,0,0,(-923956488181),0,813638647808⟩)
) (.fork (.tip ⟨0,1,0,0,0,0,220042817969,0,203409661952⟩)
 (.tip ⟨1,0,0,0,0,0,(-5553095301),0,14529261568⟩)
))
def source : Tree := (.fork source0 source1)
def reg : Ends := ⟨(1030480614796 + (880171271876 <<< 73206)) <<< 0,
(263020168223 + ((923956488181 + (310973336856 <<< 1533840)) <<< 3320)) <<< 166,
(1030480614796 + (880171271876 <<< 73206)) <<< 0,
(263020168223 + ((923956488181 + (310973336856 <<< 1533840)) <<< 3320)) <<< 166⟩
theorem good : valid reg = true := by decide +kernel
end Thomson.PackedShell.Weight.E28.A2
#print axioms Thomson.PackedShell.Weight.E28.A2.good
namespace Thomson.PackedShell.Weight.E28.A7
open Convolution Stencil
def source0 : Tree := (.tip ⟨0,0,0,0,0,0,616320184487,0,549755813888⟩)

def source1 : Tree := (.fork (.fork (.tip ⟨0,0,1,0,0,0,177082934593,0,203409661952⟩)
 (.tip ⟨0,0,0,1,0,0,(-71557867313),0,116234092544⟩)
) (.fork (.tip ⟨0,1,0,0,0,0,532663912161,0,813638647808⟩)
 (.tip ⟨1,0,0,0,0,0,29145450325,0,29058523136⟩)
))
def source : Tree := (.fork source0 source1)
def reg : Ends := ⟨((1232640368974 + (708331738372 <<< 166)) + ((532663912161 + (816072609100 <<< 1464120)) <<< 73206)) <<< 0,
500905071191 <<< 3486,
((1232640368974 + (708331738372 <<< 166)) + ((532663912161 + (816072609100 <<< 1464120)) <<< 73206)) <<< 0,
500905071191 <<< 3486⟩
theorem good : valid reg = true := by decide +kernel
end Thomson.PackedShell.Weight.E28.A7
#print axioms Thomson.PackedShell.Weight.E28.A7.good
namespace Thomson.PackedShell.Weight.E28.A13
open Convolution Stencil
def source0 : Tree := (.tip ⟨0,0,0,0,0,0,1613513110615,0,1099511627776⟩)

def source1 : Tree := (.fork (.fork (.tip ⟨0,0,1,0,0,0,603264426683,0,406819323904⟩)
 (.tip ⟨0,0,0,1,0,0,482027204735,0,406819323904⟩)
) (.fork (.tip ⟨0,1,0,0,0,0,(-12836185319),0,14529261568⟩)
 (.tip ⟨1,0,0,0,0,0,1100419340239,0,813638647808⟩)
))
def source : Tree := (.fork source0 source1)
def reg : Ends := ⟨((1613513110615 + (1206528853366 <<< 166)) + ((964054409470 + (1100419340239 <<< 1533840)) <<< 3486)) <<< 0,
718826377864 <<< 73206,
((1613513110615 + (1206528853366 <<< 166)) + ((964054409470 + (1100419340239 <<< 1533840)) <<< 3486)) <<< 0,
718826377864 <<< 73206⟩
theorem good : valid reg = true := by decide +kernel
end Thomson.PackedShell.Weight.E28.A13
#print axioms Thomson.PackedShell.Weight.E28.A13.good
