import G725Unified
import RefinedG725
namespace UnsplitG725
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
theorem all3236 : statement all3096 ∧ statement RefinedG725.all :=
  ⟨all3096, RefinedG725.all⟩
end UnsplitG725
#print axioms UnsplitG725.all3236
