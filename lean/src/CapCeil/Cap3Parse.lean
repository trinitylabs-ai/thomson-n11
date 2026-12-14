import CapCeil.Cap3Row

/-! # O(1)-Stack UTF-8 String Parsers (`parseL8`, `parseW8`) for Compact Certificate Data

100% pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axiom`), using `String.toUTF8` + tail-recursive
`ByteArray` scanning so `CapW{k}Data.lean` elaborates in ~10s with < 250 MB RAM and runs in O(1) stack
frames inside compiled `native_decide` checks of arbitrary size.
-/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star

def parseIntsBA (ba : ByteArray) : ℕ → ℕ → Bool → Bool → ℕ → List ℤ → List ℤ
  | 0, _, false, _, _, acc => acc.reverse
  | 0, _, true, neg, cur, acc =>
      let v : ℤ := if neg then -(cur : ℤ) else (cur : ℤ)
      (v :: acc).reverse
  | fuel + 1, idx, inNum, neg, cur, acc =>
      if h : idx < ba.size then
        let b := ba[idx]
        if b == 45 then
          parseIntsBA ba fuel (idx + 1) true true 0 acc
        else if decide (48 ≤ b ∧ b ≤ 57) then
          parseIntsBA ba fuel (idx + 1) true neg (cur * 10 + (b.toNat - 48)) acc
        else if inNum then
          let v : ℤ := if neg then -(cur : ℤ) else (cur : ℤ)
          parseIntsBA ba fuel (idx + 1) false false 0 (v :: acc)
        else
          parseIntsBA ba fuel (idx + 1) false false 0 acc
      else
        if inNum then
          let v : ℤ := if neg then -(cur : ℤ) else (cur : ℤ)
          (v :: acc).reverse
        else acc.reverse

def parseInts8 (s : String) : List ℤ :=
  let ba := s.toUTF8
  parseIntsBA ba (ba.size + 1) 0 false false 0 []

def parseL8 (n : ℕ) (s : String) : List (List ℤ) :=
  unflattenL n n (parseInts8 s) []

def parseW8 (nw : ℕ) (s : String) : List CS3 :=
  decodeW nw (parseInts8 s) []

end Thomson.Cap3
