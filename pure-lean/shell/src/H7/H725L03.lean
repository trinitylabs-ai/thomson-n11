import GlobalList725
import H725N096
import H725N097
import H725N098
import H725N099
import H725N100
import H725N101
import H725N102
import H725N103
import H725N104
import H725N105
import H725N106
import H725N107
import H725N108
import H725N109
import H725N110
import H725N111
import H725N112
import H725N113
import H725N114
import H725N115
import H725N116
import H725N117
import H725N118
import H725N119
import H725N120
import H725N121
import H725N122
import H725N123
import H725N124
import H725N125
import H725N126
import H725N127
namespace H725L03
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨96, H725N096.blocks, H725N096.done⟩,
⟨97, H725N097.blocks, H725N097.done⟩,
⟨98, H725N098.blocks, H725N098.done⟩,
⟨99, H725N099.blocks, H725N099.done⟩,
⟨100, H725N100.blocks, H725N100.done⟩,
⟨101, H725N101.blocks, H725N101.done⟩,
⟨102, H725N102.blocks, H725N102.done⟩,
⟨103, H725N103.blocks, H725N103.done⟩,
⟨104, H725N104.blocks, H725N104.done⟩,
⟨105, H725N105.blocks, H725N105.done⟩,
⟨106, H725N106.blocks, H725N106.done⟩,
⟨107, H725N107.blocks, H725N107.done⟩,
⟨108, H725N108.blocks, H725N108.done⟩,
⟨109, H725N109.blocks, H725N109.done⟩,
⟨110, H725N110.blocks, H725N110.done⟩,
⟨111, H725N111.blocks, H725N111.done⟩,
⟨112, H725N112.blocks, H725N112.done⟩,
⟨113, H725N113.blocks, H725N113.done⟩,
⟨114, H725N114.blocks, H725N114.done⟩,
⟨115, H725N115.blocks, H725N115.done⟩,
⟨116, H725N116.blocks, H725N116.done⟩,
⟨117, H725N117.blocks, H725N117.done⟩,
⟨118, H725N118.blocks, H725N118.done⟩,
⟨119, H725N119.blocks, H725N119.done⟩,
⟨120, H725N120.blocks, H725N120.done⟩,
⟨121, H725N121.blocks, H725N121.done⟩,
⟨122, H725N122.blocks, H725N122.done⟩,
⟨123, H725N123.blocks, H725N123.done⟩,
⟨124, H725N124.blocks, H725N124.done⟩,
⟨125, H725N125.blocks, H725N125.done⟩,
⟨126, H725N126.blocks, H725N126.done⟩,
⟨127, H725N127.blocks, H725N127.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L03
#print axioms H725L03.shape
