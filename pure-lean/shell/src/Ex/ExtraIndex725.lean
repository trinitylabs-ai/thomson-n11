import GlobalList725
import ExtraH725N010
import ExtraH725N028
import ExtraH725N038
import ExtraH725N045
import ExtraH725N046
import ExtraH725N050
import ExtraH725N058
import ExtraH725N061
import ExtraH725N078
namespace GlobalGram
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
def extras : List Bundle := [⟨10, ExtraH725N010.blocks, ExtraH725N010.done⟩,
⟨28, ExtraH725N028.blocks, ExtraH725N028.done⟩,
⟨38, ExtraH725N038.blocks, ExtraH725N038.done⟩,
⟨45, ExtraH725N045.blocks, ExtraH725N045.done⟩,
⟨46, ExtraH725N046.blocks, ExtraH725N046.done⟩,
⟨50, ExtraH725N050.blocks, ExtraH725N050.done⟩,
⟨58, ExtraH725N058.blocks, ExtraH725N058.done⟩,
⟨61, ExtraH725N061.blocks, ExtraH725N061.done⟩,
⟨78, ExtraH725N078.blocks, ExtraH725N078.done⟩]
theorem extra_all : extras.map Bundle.id = [10,28,38,45,46,50,58,61,78] ∧
    ∀ c ∈ extras, c.blocks.all check = true := ⟨by decide +kernel,fun c _ => c.checked⟩
end GlobalGram
#print axioms GlobalGram.extra_all
