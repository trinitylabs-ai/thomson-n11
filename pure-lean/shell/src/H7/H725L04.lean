import GlobalList725
import H725N128
import H725N129
import H725N130
import H725N131
import H725N132
import H725N133
import H725N134
import H725N135
import H725N136
import H725N137
import H725N138
import H725N139
import H725N140
import H725N141
import H725N142
import H725N143
import H725N144
import H725N145
import H725N146
import H725N147
import H725N148
import H725N149
import H725N150
import H725N151
import H725N152
import H725N153
import H725N154
import H725N155
import H725N156
import H725N157
import H725N158
import H725N159
namespace H725L04
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨128, H725N128.blocks, H725N128.done⟩,
⟨129, H725N129.blocks, H725N129.done⟩,
⟨130, H725N130.blocks, H725N130.done⟩,
⟨131, H725N131.blocks, H725N131.done⟩,
⟨132, H725N132.blocks, H725N132.done⟩,
⟨133, H725N133.blocks, H725N133.done⟩,
⟨134, H725N134.blocks, H725N134.done⟩,
⟨135, H725N135.blocks, H725N135.done⟩,
⟨136, H725N136.blocks, H725N136.done⟩,
⟨137, H725N137.blocks, H725N137.done⟩,
⟨138, H725N138.blocks, H725N138.done⟩,
⟨139, H725N139.blocks, H725N139.done⟩,
⟨140, H725N140.blocks, H725N140.done⟩,
⟨141, H725N141.blocks, H725N141.done⟩,
⟨142, H725N142.blocks, H725N142.done⟩,
⟨143, H725N143.blocks, H725N143.done⟩,
⟨144, H725N144.blocks, H725N144.done⟩,
⟨145, H725N145.blocks, H725N145.done⟩,
⟨146, H725N146.blocks, H725N146.done⟩,
⟨147, H725N147.blocks, H725N147.done⟩,
⟨148, H725N148.blocks, H725N148.done⟩,
⟨149, H725N149.blocks, H725N149.done⟩,
⟨150, H725N150.blocks, H725N150.done⟩,
⟨151, H725N151.blocks, H725N151.done⟩,
⟨152, H725N152.blocks, H725N152.done⟩,
⟨153, H725N153.blocks, H725N153.done⟩,
⟨154, H725N154.blocks, H725N154.done⟩,
⟨155, H725N155.blocks, H725N155.done⟩,
⟨156, H725N156.blocks, H725N156.done⟩,
⟨157, H725N157.blocks, H725N157.done⟩,
⟨158, H725N158.blocks, H725N158.done⟩,
⟨159, H725N159.blocks, H725N159.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L04
#print axioms H725L04.shape
