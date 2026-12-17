import PrismCycle
namespace Thomson.Prism.Stream
/-! Candidate unpacking. The resulting value *itself* must still be proved
equal to the original price by kernel reduction. No assumption about the
encoder's range or signed carry convention occurs in the logical statement. -/
def stretch : Nat → Nat → Nat → Nat
  | 0,_,v => v
  | k+1,h,v => stretch k (2*h) (v ||| (v <<< h))

def split (j : Nat) (v : Nat) :=
  let k := 128 <<< (14-j)
  let mask := stretch j (6*k) ((1<<<k)-1)
  let kept := v &&& mask
  kept + ((v-kept) <<< (2*k))
def inflate (u : Nat) :=
  (List.range 15).foldl (fun v j => split j v) u
def word (u : Nat) : Int :=
  ((inflate u:Int) - Int.ofNat (2^127 * Cycle.rep 384 23557)) % (Cycle.modulus 384 23557:Int)
end Thomson.Prism.Stream
