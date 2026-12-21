import GlobalList725
import H725N288
import H725N289
import H725N290
import H725N291
import H725N292
import H725N293
import H725N294
import H725N295
import H725N296
import H725N297
import H725N298
import H725N299
import H725N300
import H725N301
import H725N302
import H725N303
import H725N304
import H725N305
import H725N306
import H725N307
import H725N308
import H725N309
import H725N310
import H725N311
import H725N312
import H725N313
import H725N314
import H725N315
import H725N316
import H725N317
import H725N318
import H725N319
namespace H725L09
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨288, H725N288.blocks, H725N288.done⟩,
⟨289, H725N289.blocks, H725N289.done⟩,
⟨290, H725N290.blocks, H725N290.done⟩,
⟨291, H725N291.blocks, H725N291.done⟩,
⟨292, H725N292.blocks, H725N292.done⟩,
⟨293, H725N293.blocks, H725N293.done⟩,
⟨294, H725N294.blocks, H725N294.done⟩,
⟨295, H725N295.blocks, H725N295.done⟩,
⟨296, H725N296.blocks, H725N296.done⟩,
⟨297, H725N297.blocks, H725N297.done⟩,
⟨298, H725N298.blocks, H725N298.done⟩,
⟨299, H725N299.blocks, H725N299.done⟩,
⟨300, H725N300.blocks, H725N300.done⟩,
⟨301, H725N301.blocks, H725N301.done⟩,
⟨302, H725N302.blocks, H725N302.done⟩,
⟨303, H725N303.blocks, H725N303.done⟩,
⟨304, H725N304.blocks, H725N304.done⟩,
⟨305, H725N305.blocks, H725N305.done⟩,
⟨306, H725N306.blocks, H725N306.done⟩,
⟨307, H725N307.blocks, H725N307.done⟩,
⟨308, H725N308.blocks, H725N308.done⟩,
⟨309, H725N309.blocks, H725N309.done⟩,
⟨310, H725N310.blocks, H725N310.done⟩,
⟨311, H725N311.blocks, H725N311.done⟩,
⟨312, H725N312.blocks, H725N312.done⟩,
⟨313, H725N313.blocks, H725N313.done⟩,
⟨314, H725N314.blocks, H725N314.done⟩,
⟨315, H725N315.blocks, H725N315.done⟩,
⟨316, H725N316.blocks, H725N316.done⟩,
⟨317, H725N317.blocks, H725N317.done⟩,
⟨318, H725N318.blocks, H725N318.done⟩,
⟨319, H725N319.blocks, H725N319.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L09
#print axioms H725L09.shape
