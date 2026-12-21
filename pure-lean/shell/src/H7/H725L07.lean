import GlobalList725
import H725N224
import H725N225
import H725N226
import H725N227
import H725N228
import H725N229
import H725N230
import H725N231
import H725N232
import H725N233
import H725N234
import H725N235
import H725N236
import H725N237
import H725N238
import H725N239
import H725N240
import H725N241
import H725N242
import H725N243
import H725N244
import H725N245
import H725N246
import H725N247
import H725N248
import H725N249
import H725N250
import H725N251
import H725N252
import H725N253
import H725N254
import H725N255
namespace H725L07
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨224, H725N224.blocks, H725N224.done⟩,
⟨225, H725N225.blocks, H725N225.done⟩,
⟨226, H725N226.blocks, H725N226.done⟩,
⟨227, H725N227.blocks, H725N227.done⟩,
⟨228, H725N228.blocks, H725N228.done⟩,
⟨229, H725N229.blocks, H725N229.done⟩,
⟨230, H725N230.blocks, H725N230.done⟩,
⟨231, H725N231.blocks, H725N231.done⟩,
⟨232, H725N232.blocks, H725N232.done⟩,
⟨233, H725N233.blocks, H725N233.done⟩,
⟨234, H725N234.blocks, H725N234.done⟩,
⟨235, H725N235.blocks, H725N235.done⟩,
⟨236, H725N236.blocks, H725N236.done⟩,
⟨237, H725N237.blocks, H725N237.done⟩,
⟨238, H725N238.blocks, H725N238.done⟩,
⟨239, H725N239.blocks, H725N239.done⟩,
⟨240, H725N240.blocks, H725N240.done⟩,
⟨241, H725N241.blocks, H725N241.done⟩,
⟨242, H725N242.blocks, H725N242.done⟩,
⟨243, H725N243.blocks, H725N243.done⟩,
⟨244, H725N244.blocks, H725N244.done⟩,
⟨245, H725N245.blocks, H725N245.done⟩,
⟨246, H725N246.blocks, H725N246.done⟩,
⟨247, H725N247.blocks, H725N247.done⟩,
⟨248, H725N248.blocks, H725N248.done⟩,
⟨249, H725N249.blocks, H725N249.done⟩,
⟨250, H725N250.blocks, H725N250.done⟩,
⟨251, H725N251.blocks, H725N251.done⟩,
⟨252, H725N252.blocks, H725N252.done⟩,
⟨253, H725N253.blocks, H725N253.done⟩,
⟨254, H725N254.blocks, H725N254.done⟩,
⟨255, H725N255.blocks, H725N255.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L07
#print axioms H725L07.shape
