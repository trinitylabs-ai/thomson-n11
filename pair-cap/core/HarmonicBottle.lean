import HarmonicStore
namespace Thomson.Radix.Fan
def bottle : Nat → Nat → UV
  | 0,_ => []
  | k+1,w => (w%16,(w>>>4)%16,(((w>>>8)%(2^384):Nat):Int)-(2^383:Int)) ::
       bottle k (w>>>392)
end Thomson.Radix.Fan
