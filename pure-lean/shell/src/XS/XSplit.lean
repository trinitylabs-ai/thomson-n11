import WCode
namespace XSplit
open PFrame
def left (s : Domain) (j : Nat) (c : Int) : Domain :=
  let q : RatEnd := ⟨c,262144⟩
  if j = 0 then ⟨⟨s.x.lo,q⟩,s.y,s.z⟩ else if j = 1 then ⟨s.x,⟨s.y.lo,q⟩,s.z⟩ else ⟨s.x,s.y,⟨s.z.lo,q⟩⟩
def right (s : Domain) (j : Nat) (c : Int) : Domain :=
  let q : RatEnd := ⟨c,262144⟩
  if j = 0 then ⟨⟨q,s.x.hi⟩,s.y,s.z⟩ else if j = 1 then ⟨s.x,⟨q,s.y.hi⟩,s.z⟩ else ⟨s.x,s.y,⟨q,s.z.hi⟩⟩
end XSplit
