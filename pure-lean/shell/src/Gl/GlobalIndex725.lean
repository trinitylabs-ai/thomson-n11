import H725L00
import H725L01
import H725L02
import H725L03
import H725L04
import H725L05
import H725L06
import H725L07
import H725L08
import H725L09
import H725L10
import H725L11
import H725L12
namespace GlobalGram
set_option maxRecDepth 27000
set_option maxHeartbeats 26000000
set_option Elab.async false
def ledger : List Bundle := H725L00.items ++ H725L01.items ++ H725L02.items ++ H725L03.items ++ H725L04.items ++ H725L05.items ++ H725L06.items ++ H725L07.items ++ H725L08.items ++ H725L09.items ++ H725L10.items ++ H725L11.items ++ H725L12.items
theorem all_prices : ledger.map Bundle.id = List.range 402 ∧
    ∀ c ∈ ledger, c.blocks.map Block.n = widths ∧ c.blocks.all check = true := by
  have h : ledger.all (fun c => decide (c.blocks.map Block.n = widths)) = true := by
    simp only [ledger,List.all_append,H725L00.shape,H725L01.shape,H725L02.shape,H725L03.shape,H725L04.shape,H725L05.shape,H725L06.shape,H725L07.shape,H725L08.shape,H725L09.shape,H725L10.shape,H725L11.shape,H725L12.shape,Bool.and_self]
  refine ⟨by decide +kernel,?_⟩
  intro c hc
  exact ⟨of_decide_eq_true (List.all_eq_true.mp h _ hc),c.checked⟩
end GlobalGram
#print axioms GlobalGram.all_prices
