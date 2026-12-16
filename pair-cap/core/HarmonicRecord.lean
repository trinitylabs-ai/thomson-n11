import HarmonicGoods
namespace Thomson.Radix.Fan
open Ideal Collection
def balance (v w r : Vec) :=
  (join 8192 (join 8192 v w) (scale (-1) r)).all (fun q => q.2 == 0)
inductive Passage (rs : List Raw) (m : Nat) : Nat → Nat → Vec → Prop where
  | unit {i j : Nat} {v : List UV} {w : List Nat} {r : Vec} :
    tests rs m i v = true → fits ((all4 m).drop i) v w = true → paid v w r = true →
    i + v.length = j → Passage rs m i j r
  | glue {i j k : Nat} {a b c : Vec} : Passage rs m i j a → Passage rs m j k b →
    balance a b c = true → Passage rs m i k c
inductive Account (rs : List Raw) : Nat → Nat → Vec → Prop where
  | atom {m n : Nat} {r : Vec} :
    Passage rs m 0 n r → (all4 m).length = n → Account rs m (m+1) r
  | glue {i j k : Nat} {a b c : Vec} : Account rs i j a → Account rs j k b →
    balance a b c = true → Account rs i k c
end Thomson.Radix.Fan
