import GlobalList725
import H725N160
import H725N161
import H725N162
import H725N163
import H725N164
import H725N165
import H725N166
import H725N167
import H725N168
import H725N169
import H725N170
import H725N171
import H725N172
import H725N173
import H725N174
import H725N175
import H725N176
import H725N177
import H725N178
import H725N179
import H725N180
import H725N181
import H725N182
import H725N183
import H725N184
import H725N185
import H725N186
import H725N187
import H725N188
import H725N189
import H725N190
import H725N191
namespace H725L05
open GlobalGram
set_option Elab.async true
set_option maxHeartbeats 5500000
set_option maxRecDepth 23000
def items : List Bundle := [
⟨160, H725N160.blocks, H725N160.done⟩,
⟨161, H725N161.blocks, H725N161.done⟩,
⟨162, H725N162.blocks, H725N162.done⟩,
⟨163, H725N163.blocks, H725N163.done⟩,
⟨164, H725N164.blocks, H725N164.done⟩,
⟨165, H725N165.blocks, H725N165.done⟩,
⟨166, H725N166.blocks, H725N166.done⟩,
⟨167, H725N167.blocks, H725N167.done⟩,
⟨168, H725N168.blocks, H725N168.done⟩,
⟨169, H725N169.blocks, H725N169.done⟩,
⟨170, H725N170.blocks, H725N170.done⟩,
⟨171, H725N171.blocks, H725N171.done⟩,
⟨172, H725N172.blocks, H725N172.done⟩,
⟨173, H725N173.blocks, H725N173.done⟩,
⟨174, H725N174.blocks, H725N174.done⟩,
⟨175, H725N175.blocks, H725N175.done⟩,
⟨176, H725N176.blocks, H725N176.done⟩,
⟨177, H725N177.blocks, H725N177.done⟩,
⟨178, H725N178.blocks, H725N178.done⟩,
⟨179, H725N179.blocks, H725N179.done⟩,
⟨180, H725N180.blocks, H725N180.done⟩,
⟨181, H725N181.blocks, H725N181.done⟩,
⟨182, H725N182.blocks, H725N182.done⟩,
⟨183, H725N183.blocks, H725N183.done⟩,
⟨184, H725N184.blocks, H725N184.done⟩,
⟨185, H725N185.blocks, H725N185.done⟩,
⟨186, H725N186.blocks, H725N186.done⟩,
⟨187, H725N187.blocks, H725N187.done⟩,
⟨188, H725N188.blocks, H725N188.done⟩,
⟨189, H725N189.blocks, H725N189.done⟩,
⟨190, H725N190.blocks, H725N190.done⟩,
⟨191, H725N191.blocks, H725N191.done⟩]
theorem shape : items.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by decide +kernel
end H725L05
#print axioms H725L05.shape
