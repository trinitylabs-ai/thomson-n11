import GlobalList725
import H725N192
import H725N193
import H725N194
import H725N195
import H725N196
import H725N197
import H725N198
import H725N199
import H725N200
import H725N201
import H725N202
import H725N203
import H725N204
import H725N205
import H725N206
import H725N207
import H725N208
import H725N209
import H725N210
import H725N211
import H725N212
import H725N213
import H725N214
import H725N215
import H725N216
import H725N217
import H725N218
import H725N219
import H725N220
import H725N221
import H725N222
import H725N223
namespace H725L06
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨192, H725N192.blocks, H725N192.done⟩,
⟨193, H725N193.blocks, H725N193.done⟩,
⟨194, H725N194.blocks, H725N194.done⟩,
⟨195, H725N195.blocks, H725N195.done⟩,
⟨196, H725N196.blocks, H725N196.done⟩,
⟨197, H725N197.blocks, H725N197.done⟩,
⟨198, H725N198.blocks, H725N198.done⟩,
⟨199, H725N199.blocks, H725N199.done⟩,
⟨200, H725N200.blocks, H725N200.done⟩,
⟨201, H725N201.blocks, H725N201.done⟩,
⟨202, H725N202.blocks, H725N202.done⟩,
⟨203, H725N203.blocks, H725N203.done⟩,
⟨204, H725N204.blocks, H725N204.done⟩,
⟨205, H725N205.blocks, H725N205.done⟩,
⟨206, H725N206.blocks, H725N206.done⟩,
⟨207, H725N207.blocks, H725N207.done⟩,
⟨208, H725N208.blocks, H725N208.done⟩,
⟨209, H725N209.blocks, H725N209.done⟩,
⟨210, H725N210.blocks, H725N210.done⟩,
⟨211, H725N211.blocks, H725N211.done⟩,
⟨212, H725N212.blocks, H725N212.done⟩,
⟨213, H725N213.blocks, H725N213.done⟩,
⟨214, H725N214.blocks, H725N214.done⟩,
⟨215, H725N215.blocks, H725N215.done⟩,
⟨216, H725N216.blocks, H725N216.done⟩,
⟨217, H725N217.blocks, H725N217.done⟩,
⟨218, H725N218.blocks, H725N218.done⟩,
⟨219, H725N219.blocks, H725N219.done⟩,
⟨220, H725N220.blocks, H725N220.done⟩,
⟨221, H725N221.blocks, H725N221.done⟩,
⟨222, H725N222.blocks, H725N222.done⟩,
⟨223, H725N223.blocks, H725N223.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L06
#print axioms H725L06.shape
