import GlobalList725
import H725N384
import H725N385
import H725N386
import H725N387
import H725N388
import H725N389
import H725N390
import H725N391
import H725N392
import H725N393
import H725N394
import H725N395
import H725N396
import H725N397
import H725N398
import H725N399
import H725N400
import H725N401
namespace H725L12
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨384, H725N384.blocks, H725N384.done⟩,
⟨385, H725N385.blocks, H725N385.done⟩,
⟨386, H725N386.blocks, H725N386.done⟩,
⟨387, H725N387.blocks, H725N387.done⟩,
⟨388, H725N388.blocks, H725N388.done⟩,
⟨389, H725N389.blocks, H725N389.done⟩,
⟨390, H725N390.blocks, H725N390.done⟩,
⟨391, H725N391.blocks, H725N391.done⟩,
⟨392, H725N392.blocks, H725N392.done⟩,
⟨393, H725N393.blocks, H725N393.done⟩,
⟨394, H725N394.blocks, H725N394.done⟩,
⟨395, H725N395.blocks, H725N395.done⟩,
⟨396, H725N396.blocks, H725N396.done⟩,
⟨397, H725N397.blocks, H725N397.done⟩,
⟨398, H725N398.blocks, H725N398.done⟩,
⟨399, H725N399.blocks, H725N399.done⟩,
⟨400, H725N400.blocks, H725N400.done⟩,
⟨401, H725N401.blocks, H725N401.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L12
#print axioms H725L12.shape
