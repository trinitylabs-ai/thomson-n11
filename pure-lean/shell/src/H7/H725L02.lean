import GlobalList725
import H725N064
import H725N065
import H725N066
import H725N067
import H725N068
import H725N069
import H725N070
import H725N071
import H725N072
import H725N073
import H725N074
import H725N075
import H725N076
import H725N077
import H725N078
import H725N079
import H725N080
import H725N081
import H725N082
import H725N083
import H725N084
import H725N085
import H725N086
import H725N087
import H725N088
import H725N089
import H725N090
import H725N091
import H725N092
import H725N093
import H725N094
import H725N095
namespace H725L02
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨64, H725N064.blocks, H725N064.done⟩,
⟨65, H725N065.blocks, H725N065.done⟩,
⟨66, H725N066.blocks, H725N066.done⟩,
⟨67, H725N067.blocks, H725N067.done⟩,
⟨68, H725N068.blocks, H725N068.done⟩,
⟨69, H725N069.blocks, H725N069.done⟩,
⟨70, H725N070.blocks, H725N070.done⟩,
⟨71, H725N071.blocks, H725N071.done⟩,
⟨72, H725N072.blocks, H725N072.done⟩,
⟨73, H725N073.blocks, H725N073.done⟩,
⟨74, H725N074.blocks, H725N074.done⟩,
⟨75, H725N075.blocks, H725N075.done⟩,
⟨76, H725N076.blocks, H725N076.done⟩,
⟨77, H725N077.blocks, H725N077.done⟩,
⟨78, H725N078.blocks, H725N078.done⟩,
⟨79, H725N079.blocks, H725N079.done⟩,
⟨80, H725N080.blocks, H725N080.done⟩,
⟨81, H725N081.blocks, H725N081.done⟩,
⟨82, H725N082.blocks, H725N082.done⟩,
⟨83, H725N083.blocks, H725N083.done⟩,
⟨84, H725N084.blocks, H725N084.done⟩,
⟨85, H725N085.blocks, H725N085.done⟩,
⟨86, H725N086.blocks, H725N086.done⟩,
⟨87, H725N087.blocks, H725N087.done⟩,
⟨88, H725N088.blocks, H725N088.done⟩,
⟨89, H725N089.blocks, H725N089.done⟩,
⟨90, H725N090.blocks, H725N090.done⟩,
⟨91, H725N091.blocks, H725N091.done⟩,
⟨92, H725N092.blocks, H725N092.done⟩,
⟨93, H725N093.blocks, H725N093.done⟩,
⟨94, H725N094.blocks, H725N094.done⟩,
⟨95, H725N095.blocks, H725N095.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L02
#print axioms H725L02.shape
