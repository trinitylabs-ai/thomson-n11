import GlobalList725
import H725N320
import H725N321
import H725N322
import H725N323
import H725N324
import H725N325
import H725N326
import H725N327
import H725N328
import H725N329
import H725N330
import H725N331
import H725N332
import H725N333
import H725N334
import H725N335
import H725N336
import H725N337
import H725N338
import H725N339
import H725N340
import H725N341
import H725N342
import H725N343
import H725N344
import H725N345
import H725N346
import H725N347
import H725N348
import H725N349
import H725N350
import H725N351
namespace H725L10
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨320, H725N320.blocks, H725N320.done⟩,
⟨321, H725N321.blocks, H725N321.done⟩,
⟨322, H725N322.blocks, H725N322.done⟩,
⟨323, H725N323.blocks, H725N323.done⟩,
⟨324, H725N324.blocks, H725N324.done⟩,
⟨325, H725N325.blocks, H725N325.done⟩,
⟨326, H725N326.blocks, H725N326.done⟩,
⟨327, H725N327.blocks, H725N327.done⟩,
⟨328, H725N328.blocks, H725N328.done⟩,
⟨329, H725N329.blocks, H725N329.done⟩,
⟨330, H725N330.blocks, H725N330.done⟩,
⟨331, H725N331.blocks, H725N331.done⟩,
⟨332, H725N332.blocks, H725N332.done⟩,
⟨333, H725N333.blocks, H725N333.done⟩,
⟨334, H725N334.blocks, H725N334.done⟩,
⟨335, H725N335.blocks, H725N335.done⟩,
⟨336, H725N336.blocks, H725N336.done⟩,
⟨337, H725N337.blocks, H725N337.done⟩,
⟨338, H725N338.blocks, H725N338.done⟩,
⟨339, H725N339.blocks, H725N339.done⟩,
⟨340, H725N340.blocks, H725N340.done⟩,
⟨341, H725N341.blocks, H725N341.done⟩,
⟨342, H725N342.blocks, H725N342.done⟩,
⟨343, H725N343.blocks, H725N343.done⟩,
⟨344, H725N344.blocks, H725N344.done⟩,
⟨345, H725N345.blocks, H725N345.done⟩,
⟨346, H725N346.blocks, H725N346.done⟩,
⟨347, H725N347.blocks, H725N347.done⟩,
⟨348, H725N348.blocks, H725N348.done⟩,
⟨349, H725N349.blocks, H725N349.done⟩,
⟨350, H725N350.blocks, H725N350.done⟩,
⟨351, H725N351.blocks, H725N351.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L10
#print axioms H725L10.shape
