import GlobalList725
import H725N352
import H725N353
import H725N354
import H725N355
import H725N356
import H725N357
import H725N358
import H725N359
import H725N360
import H725N361
import H725N362
import H725N363
import H725N364
import H725N365
import H725N366
import H725N367
import H725N368
import H725N369
import H725N370
import H725N371
import H725N372
import H725N373
import H725N374
import H725N375
import H725N376
import H725N377
import H725N378
import H725N379
import H725N380
import H725N381
import H725N382
import H725N383
namespace H725L11
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨352, H725N352.blocks, H725N352.done⟩,
⟨353, H725N353.blocks, H725N353.done⟩,
⟨354, H725N354.blocks, H725N354.done⟩,
⟨355, H725N355.blocks, H725N355.done⟩,
⟨356, H725N356.blocks, H725N356.done⟩,
⟨357, H725N357.blocks, H725N357.done⟩,
⟨358, H725N358.blocks, H725N358.done⟩,
⟨359, H725N359.blocks, H725N359.done⟩,
⟨360, H725N360.blocks, H725N360.done⟩,
⟨361, H725N361.blocks, H725N361.done⟩,
⟨362, H725N362.blocks, H725N362.done⟩,
⟨363, H725N363.blocks, H725N363.done⟩,
⟨364, H725N364.blocks, H725N364.done⟩,
⟨365, H725N365.blocks, H725N365.done⟩,
⟨366, H725N366.blocks, H725N366.done⟩,
⟨367, H725N367.blocks, H725N367.done⟩,
⟨368, H725N368.blocks, H725N368.done⟩,
⟨369, H725N369.blocks, H725N369.done⟩,
⟨370, H725N370.blocks, H725N370.done⟩,
⟨371, H725N371.blocks, H725N371.done⟩,
⟨372, H725N372.blocks, H725N372.done⟩,
⟨373, H725N373.blocks, H725N373.done⟩,
⟨374, H725N374.blocks, H725N374.done⟩,
⟨375, H725N375.blocks, H725N375.done⟩,
⟨376, H725N376.blocks, H725N376.done⟩,
⟨377, H725N377.blocks, H725N377.done⟩,
⟨378, H725N378.blocks, H725N378.done⟩,
⟨379, H725N379.blocks, H725N379.done⟩,
⟨380, H725N380.blocks, H725N380.done⟩,
⟨381, H725N381.blocks, H725N381.done⟩,
⟨382, H725N382.blocks, H725N382.done⟩,
⟨383, H725N383.blocks, H725N383.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L11
#print axioms H725L11.shape
