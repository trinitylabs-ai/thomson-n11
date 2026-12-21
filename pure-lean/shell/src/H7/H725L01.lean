import GlobalList725
import H725N032
import H725N033
import H725N034
import H725N035
import H725N036
import H725N037
import H725N038
import H725N039
import H725N040
import H725N041
import H725N042
import H725N043
import H725N044
import H725N045
import H725N046
import H725N047
import H725N048
import H725N049
import H725N050
import H725N051
import H725N052
import H725N053
import H725N054
import H725N055
import H725N056
import H725N057
import H725N058
import H725N059
import H725N060
import H725N061
import H725N062
import H725N063
namespace H725L01
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨32, H725N032.blocks, H725N032.done⟩,
⟨33, H725N033.blocks, H725N033.done⟩,
⟨34, H725N034.blocks, H725N034.done⟩,
⟨35, H725N035.blocks, H725N035.done⟩,
⟨36, H725N036.blocks, H725N036.done⟩,
⟨37, H725N037.blocks, H725N037.done⟩,
⟨38, H725N038.blocks, H725N038.done⟩,
⟨39, H725N039.blocks, H725N039.done⟩,
⟨40, H725N040.blocks, H725N040.done⟩,
⟨41, H725N041.blocks, H725N041.done⟩,
⟨42, H725N042.blocks, H725N042.done⟩,
⟨43, H725N043.blocks, H725N043.done⟩,
⟨44, H725N044.blocks, H725N044.done⟩,
⟨45, H725N045.blocks, H725N045.done⟩,
⟨46, H725N046.blocks, H725N046.done⟩,
⟨47, H725N047.blocks, H725N047.done⟩,
⟨48, H725N048.blocks, H725N048.done⟩,
⟨49, H725N049.blocks, H725N049.done⟩,
⟨50, H725N050.blocks, H725N050.done⟩,
⟨51, H725N051.blocks, H725N051.done⟩,
⟨52, H725N052.blocks, H725N052.done⟩,
⟨53, H725N053.blocks, H725N053.done⟩,
⟨54, H725N054.blocks, H725N054.done⟩,
⟨55, H725N055.blocks, H725N055.done⟩,
⟨56, H725N056.blocks, H725N056.done⟩,
⟨57, H725N057.blocks, H725N057.done⟩,
⟨58, H725N058.blocks, H725N058.done⟩,
⟨59, H725N059.blocks, H725N059.done⟩,
⟨60, H725N060.blocks, H725N060.done⟩,
⟨61, H725N061.blocks, H725N061.done⟩,
⟨62, H725N062.blocks, H725N062.done⟩,
⟨63, H725N063.blocks, H725N063.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L01
#print axioms H725L01.shape
