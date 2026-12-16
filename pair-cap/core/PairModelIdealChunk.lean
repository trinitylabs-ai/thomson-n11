import PairModelIdeal

namespace Thomson.Radix.Ideal
open Thomson.Radix.Collection

/-- Twelve low bits for the physical slot, one sign bit and
the remaining bits for the unsigned price. -/
def unpack (width : Nat) : Nat → Nat → Vec
  | 0,_ => []
  | n+1,x =>
    let z := x % (2^width)
    let a := (z / 8192 : Nat)
    (z % 4096,if (z/4096)%2 = 0 then (a:Int) else -(a:Int)) ::
      unpack width n (x >>> width)

def agrees (u v : Vec) : Prop :=
  (join 8192 u (scale (-1) v)).all (fun t => t.2 == 0) = true
instance (u v : Vec) : Decidable (agrees u v) := by unfold agrees;infer_instance

inductive Built : Vec → Prop where
  | start (js : List Job) (v : Vec) :
      validRows js = true → agrees (sorted 12 (rows js)) v → Built v
  | add {u v : Vec} (w : Vec) :
      Built u → Built v → agrees (join 8192 u v) w → Built w

end Thomson.Radix.Ideal
