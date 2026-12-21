import GramLite725
namespace GlobalGram
structure Bundle where
  id : Nat
  blocks : List Block
  checked : blocks.all check = true

def widths := [17,17,41,54,16,70,50,9,8,7,6,5,4,3,2,23,27,7,70,50]
theorem counts : widths.length = 20 ∧ widths.sum = 486 := by decide +kernel
end GlobalGram
#print axioms GlobalGram.counts
