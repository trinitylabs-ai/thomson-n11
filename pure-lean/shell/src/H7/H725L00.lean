import GlobalList725
import H725N000
import H725N001
import H725N002
import H725N003
import H725N004
import H725N005
import H725N006
import H725N007
import H725N008
import H725N009
import H725N010
import H725N011
import H725N012
import H725N013
import H725N014
import H725N015
import H725N016
import H725N017
import H725N018
import H725N019
import H725N020
import H725N021
import H725N022
import H725N023
import H725N024
import H725N025
import H725N026
import H725N027
import H725N028
import H725N029
import H725N030
import H725N031
namespace H725L00
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨0, H725N000.blocks, H725N000.done⟩,
⟨1, H725N001.blocks, H725N001.done⟩,
⟨2, H725N002.blocks, H725N002.done⟩,
⟨3, H725N003.blocks, H725N003.done⟩,
⟨4, H725N004.blocks, H725N004.done⟩,
⟨5, H725N005.blocks, H725N005.done⟩,
⟨6, H725N006.blocks, H725N006.done⟩,
⟨7, H725N007.blocks, H725N007.done⟩,
⟨8, H725N008.blocks, H725N008.done⟩,
⟨9, H725N009.blocks, H725N009.done⟩,
⟨10, H725N010.blocks, H725N010.done⟩,
⟨11, H725N011.blocks, H725N011.done⟩,
⟨12, H725N012.blocks, H725N012.done⟩,
⟨13, H725N013.blocks, H725N013.done⟩,
⟨14, H725N014.blocks, H725N014.done⟩,
⟨15, H725N015.blocks, H725N015.done⟩,
⟨16, H725N016.blocks, H725N016.done⟩,
⟨17, H725N017.blocks, H725N017.done⟩,
⟨18, H725N018.blocks, H725N018.done⟩,
⟨19, H725N019.blocks, H725N019.done⟩,
⟨20, H725N020.blocks, H725N020.done⟩,
⟨21, H725N021.blocks, H725N021.done⟩,
⟨22, H725N022.blocks, H725N022.done⟩,
⟨23, H725N023.blocks, H725N023.done⟩,
⟨24, H725N024.blocks, H725N024.done⟩,
⟨25, H725N025.blocks, H725N025.done⟩,
⟨26, H725N026.blocks, H725N026.done⟩,
⟨27, H725N027.blocks, H725N027.done⟩,
⟨28, H725N028.blocks, H725N028.done⟩,
⟨29, H725N029.blocks, H725N029.done⟩,
⟨30, H725N030.blocks, H725N030.done⟩,
⟨31, H725N031.blocks, H725N031.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L00
#print axioms H725L00.shape
