import GlobalList725
import H725N256
import H725N257
import H725N258
import H725N259
import H725N260
import H725N261
import H725N262
import H725N263
import H725N264
import H725N265
import H725N266
import H725N267
import H725N268
import H725N269
import H725N270
import H725N271
import H725N272
import H725N273
import H725N274
import H725N275
import H725N276
import H725N277
import H725N278
import H725N279
import H725N280
import H725N281
import H725N282
import H725N283
import H725N284
import H725N285
import H725N286
import H725N287
namespace H725L08
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨256, H725N256.blocks, H725N256.done⟩,
⟨257, H725N257.blocks, H725N257.done⟩,
⟨258, H725N258.blocks, H725N258.done⟩,
⟨259, H725N259.blocks, H725N259.done⟩,
⟨260, H725N260.blocks, H725N260.done⟩,
⟨261, H725N261.blocks, H725N261.done⟩,
⟨262, H725N262.blocks, H725N262.done⟩,
⟨263, H725N263.blocks, H725N263.done⟩,
⟨264, H725N264.blocks, H725N264.done⟩,
⟨265, H725N265.blocks, H725N265.done⟩,
⟨266, H725N266.blocks, H725N266.done⟩,
⟨267, H725N267.blocks, H725N267.done⟩,
⟨268, H725N268.blocks, H725N268.done⟩,
⟨269, H725N269.blocks, H725N269.done⟩,
⟨270, H725N270.blocks, H725N270.done⟩,
⟨271, H725N271.blocks, H725N271.done⟩,
⟨272, H725N272.blocks, H725N272.done⟩,
⟨273, H725N273.blocks, H725N273.done⟩,
⟨274, H725N274.blocks, H725N274.done⟩,
⟨275, H725N275.blocks, H725N275.done⟩,
⟨276, H725N276.blocks, H725N276.done⟩,
⟨277, H725N277.blocks, H725N277.done⟩,
⟨278, H725N278.blocks, H725N278.done⟩,
⟨279, H725N279.blocks, H725N279.done⟩,
⟨280, H725N280.blocks, H725N280.done⟩,
⟨281, H725N281.blocks, H725N281.done⟩,
⟨282, H725N282.blocks, H725N282.done⟩,
⟨283, H725N283.blocks, H725N283.done⟩,
⟨284, H725N284.blocks, H725N284.done⟩,
⟨285, H725N285.blocks, H725N285.done⟩,
⟨286, H725N286.blocks, H725N286.done⟩,
⟨287, H725N287.blocks, H725N287.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L08
#print axioms H725L08.shape
