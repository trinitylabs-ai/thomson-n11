import PFrame
namespace PExact
open Box725 BoxFirst537
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
def dom : B := ⟨⟨-27788,60389⟩,⟨-27788,31676⟩,⟨54415,148564⟩⟩
def source : PFrame.Domain :=
  ⟨⟨⟨-7638104968020361,72057594037927936⟩,⟨63321740509,274877906944⟩⟩,
   ⟨⟨-7638104968020361,72057594037927936⟩,⟨132858061293,1099511627776⟩⟩,
   ⟨⟨934845241302927,4503599627370496⟩,⟨5667263,10000000⟩⟩⟩
theorem exact537 : PFrame.check row.poly source dom = true := by decide +kernel
end PExact
#print axioms PExact.exact537
