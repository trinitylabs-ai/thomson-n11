import PairModelKronMaps

namespace Thomson.Radix.Kron

def addAll : List Collection.Arm → Vec
  | [] => []
  | (a,v)::xs => Four.plus (scale a v) (addAll xs)
def Blend (v : List Collection.Arm) (y : Vec) : Prop :=
  Ideal.agrees (addAll v) y
instance (v : List Collection.Arm) (y : Vec) : Decidable (Blend v y) := by
  unfold Blend;infer_instance

end Thomson.Radix.Kron
