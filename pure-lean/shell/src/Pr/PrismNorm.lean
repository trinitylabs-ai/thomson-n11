import PrismBook
import PrismCycle
namespace Thomson.Prism.Route
def normCode (i : I) :=
  ((List.finRange 19).map fun j =>
    ((1 : Nat) <<< (384 * (2 * frozen.w i (j.val+1))))).sum
def normNum (i : I) := normCode i % Cycle.modulus 384 23557
end Thomson.Prism.Route
