import PrismPaid0
import PrismPaid1
import PrismPaid2
namespace Thomson.Prism.Route
open Thomson.EarlyJet.Price74 Thomson.DelaunayHandoff Thomson.PackedShell.Stencil
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000


set_option Elab.async false
private theorem slen {α : Type} {x y : List α} {a b : Nat}
    (u : x.length = a) (v : y.length = b) : (x ++ y).length = a+b :=
  List.length_append.trans (congrArg₂ Nat.add u v)
private theorem seq' {α : Type} {x y x' y' : List α}
    (u : x = x') (v : y = y') : x ++ y = x' ++ y' :=
  congrArg₂ (fun l r : List α => l ++ r) u v
private theorem moveTest {x y x' y' : List Poly} {i : I}
    (u : x = x') (v : y = y') (h : Tested ⟨x,y⟩ i) : Tested ⟨x',y'⟩ i := by
  cases u
  cases v
  exact h

namespace B0
private theorem count_xs_0_0_8 : xs_0_0_8.length = 8 := rfl
private theorem same1_xs_0_0_8 : xs_1_0_8 = xs_0_0_8 := rfl
private theorem same2_xs_0_0_8 : xs_2_0_8 = xs_0_0_8 := rfl
private theorem count_xs_0_128_32 : xs_0_128_32.length = 32 := rfl
private theorem same1_xs_0_128_32 : xs_1_128_32 = xs_0_128_32 := rfl
private theorem same2_xs_0_128_32 : xs_2_128_32 = xs_0_128_32 := rfl
private theorem count_xs_0_160_32 : xs_0_160_32.length = 32 := rfl
private theorem same1_xs_0_160_32 : xs_1_160_32 = xs_0_160_32 := rfl
private theorem same2_xs_0_160_32 : xs_2_160_32 = xs_0_160_32 := rfl
private theorem count_xs_0_16_16 : xs_0_16_16.length = 16 := rfl
private theorem same1_xs_0_16_16 : xs_1_16_16 = xs_0_16_16 := rfl
private theorem same2_xs_0_16_16 : xs_2_16_16 = xs_0_16_16 := rfl
private theorem count_xs_0_192_32 : xs_0_192_32.length = 32 := rfl
private theorem same1_xs_0_192_32 : xs_1_192_32 = xs_0_192_32 := rfl
private theorem same2_xs_0_192_32 : xs_2_192_32 = xs_0_192_32 := rfl
private theorem count_xs_0_224_32 : xs_0_224_32.length = 32 := rfl
private theorem same1_xs_0_224_32 : xs_1_224_32 = xs_0_224_32 := rfl
private theorem same2_xs_0_224_32 : xs_2_224_32 = xs_0_224_32 := rfl
private theorem count_xs_0_256_32 : xs_0_256_32.length = 32 := rfl
private theorem same1_xs_0_256_32 : xs_1_256_32 = xs_0_256_32 := rfl
private theorem same2_xs_0_256_32 : xs_2_256_32 = xs_0_256_32 := rfl
private theorem count_xs_0_288_32 : xs_0_288_32.length = 32 := rfl
private theorem same1_xs_0_288_32 : xs_1_288_32 = xs_0_288_32 := rfl
private theorem same2_xs_0_288_32 : xs_2_288_32 = xs_0_288_32 := rfl
private theorem count_xs_0_320_32 : xs_0_320_32.length = 32 := rfl
private theorem same1_xs_0_320_32 : xs_1_320_32 = xs_0_320_32 := rfl
private theorem same2_xs_0_320_32 : xs_2_320_32 = xs_0_320_32 := rfl
private theorem count_xs_0_32_32 : xs_0_32_32.length = 32 := rfl
private theorem same1_xs_0_32_32 : xs_1_32_32 = xs_0_32_32 := rfl
private theorem same2_xs_0_32_32 : xs_2_32_32 = xs_0_32_32 := rfl
private theorem count_xs_0_352_32 : xs_0_352_32.length = 32 := rfl
private theorem same1_xs_0_352_32 : xs_1_352_32 = xs_0_352_32 := rfl
private theorem same2_xs_0_352_32 : xs_2_352_32 = xs_0_352_32 := rfl
private theorem count_xs_0_384_11 : xs_0_384_11.length = 11 := rfl
private theorem same1_xs_0_384_11 : xs_1_384_11 = xs_0_384_11 := rfl
private theorem same2_xs_0_384_11 : xs_2_384_11 = xs_0_384_11 := rfl
private theorem count_xs_0_64_32 : xs_0_64_32.length = 32 := rfl
private theorem same1_xs_0_64_32 : xs_1_64_32 = xs_0_64_32 := rfl
private theorem same2_xs_0_64_32 : xs_2_64_32 = xs_0_64_32 := rfl
private theorem count_xs_0_8_8 : xs_0_8_8.length = 8 := rfl
private theorem same1_xs_0_8_8 : xs_1_8_8 = xs_0_8_8 := rfl
private theorem same2_xs_0_8_8 : xs_2_8_8 = xs_0_8_8 := rfl
private theorem count_xs_0_96_32 : xs_0_96_32.length = 32 := rfl
private theorem same1_xs_0_96_32 : xs_1_96_32 = xs_0_96_32 := rfl
private theorem same2_xs_0_96_32 : xs_2_96_32 = xs_0_96_32 := rfl
private theorem count_cols_0_8_32 : cols_0_8_32.length = 24 := slen count_xs_0_8_8 count_xs_0_16_16
private theorem same1_cols_0_8_32 : cols_1_8_32 = cols_0_8_32 := seq' same1_xs_0_8_8 same1_xs_0_16_16
private theorem same2_cols_0_8_32 : cols_2_8_32 = cols_0_8_32 := seq' same2_xs_0_8_8 same2_xs_0_16_16
private theorem count_cols_0_0_32 : cols_0_0_32.length = 32 := slen count_xs_0_0_8 count_cols_0_8_32
private theorem same1_cols_0_0_32 : cols_1_0_32 = cols_0_0_32 := seq' same1_xs_0_0_8 same1_cols_0_8_32
private theorem same2_cols_0_0_32 : cols_2_0_32 = cols_0_0_32 := seq' same2_xs_0_0_8 same2_cols_0_8_32
private theorem count_cols_0_32_96 : cols_0_32_96.length = 64 := slen count_xs_0_32_32 count_xs_0_64_32
private theorem same1_cols_0_32_96 : cols_1_32_96 = cols_0_32_96 := seq' same1_xs_0_32_32 same1_xs_0_64_32
private theorem same2_cols_0_32_96 : cols_2_32_96 = cols_0_32_96 := seq' same2_xs_0_32_32 same2_xs_0_64_32
private theorem count_cols_0_96_160 : cols_0_96_160.length = 64 := slen count_xs_0_96_32 count_xs_0_128_32
private theorem same1_cols_0_96_160 : cols_1_96_160 = cols_0_96_160 := seq' same1_xs_0_96_32 same1_xs_0_128_32
private theorem same2_cols_0_96_160 : cols_2_96_160 = cols_0_96_160 := seq' same2_xs_0_96_32 same2_xs_0_128_32
private theorem count_cols_0_32_160 : cols_0_32_160.length = 128 := slen count_cols_0_32_96 count_cols_0_96_160
private theorem same1_cols_0_32_160 : cols_1_32_160 = cols_0_32_160 := seq' same1_cols_0_32_96 same1_cols_0_96_160
private theorem same2_cols_0_32_160 : cols_2_32_160 = cols_0_32_160 := seq' same2_cols_0_32_96 same2_cols_0_96_160
private theorem count_cols_0_0_160 : cols_0_0_160.length = 160 := slen count_cols_0_0_32 count_cols_0_32_160
private theorem same1_cols_0_0_160 : cols_1_0_160 = cols_0_0_160 := seq' same1_cols_0_0_32 same1_cols_0_32_160
private theorem same2_cols_0_0_160 : cols_2_0_160 = cols_0_0_160 := seq' same2_cols_0_0_32 same2_cols_0_32_160
private theorem count_cols_0_160_224 : cols_0_160_224.length = 64 := slen count_xs_0_160_32 count_xs_0_192_32
private theorem same1_cols_0_160_224 : cols_1_160_224 = cols_0_160_224 := seq' same1_xs_0_160_32 same1_xs_0_192_32
private theorem same2_cols_0_160_224 : cols_2_160_224 = cols_0_160_224 := seq' same2_xs_0_160_32 same2_xs_0_192_32
private theorem count_cols_0_224_288 : cols_0_224_288.length = 64 := slen count_xs_0_224_32 count_xs_0_256_32
private theorem same1_cols_0_224_288 : cols_1_224_288 = cols_0_224_288 := seq' same1_xs_0_224_32 same1_xs_0_256_32
private theorem same2_cols_0_224_288 : cols_2_224_288 = cols_0_224_288 := seq' same2_xs_0_224_32 same2_xs_0_256_32
private theorem count_cols_0_160_288 : cols_0_160_288.length = 128 := slen count_cols_0_160_224 count_cols_0_224_288
private theorem same1_cols_0_160_288 : cols_1_160_288 = cols_0_160_288 := seq' same1_cols_0_160_224 same1_cols_0_224_288
private theorem same2_cols_0_160_288 : cols_2_160_288 = cols_0_160_288 := seq' same2_cols_0_160_224 same2_cols_0_224_288
private theorem count_cols_0_288_352 : cols_0_288_352.length = 64 := slen count_xs_0_288_32 count_xs_0_320_32
private theorem same1_cols_0_288_352 : cols_1_288_352 = cols_0_288_352 := seq' same1_xs_0_288_32 same1_xs_0_320_32
private theorem same2_cols_0_288_352 : cols_2_288_352 = cols_0_288_352 := seq' same2_xs_0_288_32 same2_xs_0_320_32
private theorem count_cols_0_352_395 : cols_0_352_395.length = 43 := slen count_xs_0_352_32 count_xs_0_384_11
private theorem same1_cols_0_352_395 : cols_1_352_395 = cols_0_352_395 := seq' same1_xs_0_352_32 same1_xs_0_384_11
private theorem same2_cols_0_352_395 : cols_2_352_395 = cols_0_352_395 := seq' same2_xs_0_352_32 same2_xs_0_384_11
private theorem count_cols_0_288_395 : cols_0_288_395.length = 107 := slen count_cols_0_288_352 count_cols_0_352_395
private theorem same1_cols_0_288_395 : cols_1_288_395 = cols_0_288_395 := seq' same1_cols_0_288_352 same1_cols_0_352_395
private theorem same2_cols_0_288_395 : cols_2_288_395 = cols_0_288_395 := seq' same2_cols_0_288_352 same2_cols_0_352_395
private theorem count_cols_0_160_395 : cols_0_160_395.length = 235 := slen count_cols_0_160_288 count_cols_0_288_395
private theorem same1_cols_0_160_395 : cols_1_160_395 = cols_0_160_395 := seq' same1_cols_0_160_288 same1_cols_0_288_395
private theorem same2_cols_0_160_395 : cols_2_160_395 = cols_0_160_395 := seq' same2_cols_0_160_288 same2_cols_0_288_395
private theorem count_cols_0_0_395 : cols_0_0_395.length = 395 := slen count_cols_0_0_160 count_cols_0_160_395
private theorem same1_cols_0_0_395 : cols_1_0_395 = cols_0_0_395 := seq' same1_cols_0_0_160 same1_cols_0_160_395
private theorem same2_cols_0_0_395 : cols_2_0_395 = cols_0_0_395 := seq' same2_cols_0_0_160 same2_cols_0_160_395
private theorem counted : (cols_0_0_395.map (bar base)).length = 395 := by
  rw [List.length_map]
  exact count_cols_0_0_395
private theorem sameM1 : (cols_1_0_395.map (bar base)) = (cols_0_0_395.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_395
private theorem sameM2 : (cols_2_0_395.map (bar base)) = (cols_0_0_395.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_395
end B0
namespace B1
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_128_32 : xs_0_128_32.length = 32 := rfl
private theorem same1_xs_0_128_32 : xs_1_128_32 = xs_0_128_32 := rfl
private theorem same2_xs_0_128_32 : xs_2_128_32 = xs_0_128_32 := rfl
private theorem count_xs_0_160_32 : xs_0_160_32.length = 32 := rfl
private theorem same1_xs_0_160_32 : xs_1_160_32 = xs_0_160_32 := rfl
private theorem same2_xs_0_160_32 : xs_2_160_32 = xs_0_160_32 := rfl
private theorem count_xs_0_192_32 : xs_0_192_32.length = 32 := rfl
private theorem same1_xs_0_192_32 : xs_1_192_32 = xs_0_192_32 := rfl
private theorem same2_xs_0_192_32 : xs_2_192_32 = xs_0_192_32 := rfl
private theorem count_xs_0_224_32 : xs_0_224_32.length = 32 := rfl
private theorem same1_xs_0_224_32 : xs_1_224_32 = xs_0_224_32 := rfl
private theorem same2_xs_0_224_32 : xs_2_224_32 = xs_0_224_32 := rfl
private theorem count_xs_0_256_32 : xs_0_256_32.length = 32 := rfl
private theorem same1_xs_0_256_32 : xs_1_256_32 = xs_0_256_32 := rfl
private theorem same2_xs_0_256_32 : xs_2_256_32 = xs_0_256_32 := rfl
private theorem count_xs_0_288_32 : xs_0_288_32.length = 32 := rfl
private theorem same1_xs_0_288_32 : xs_1_288_32 = xs_0_288_32 := rfl
private theorem same2_xs_0_288_32 : xs_2_288_32 = xs_0_288_32 := rfl
private theorem count_xs_0_320_32 : xs_0_320_32.length = 32 := rfl
private theorem same1_xs_0_320_32 : xs_1_320_32 = xs_0_320_32 := rfl
private theorem same2_xs_0_320_32 : xs_2_320_32 = xs_0_320_32 := rfl
private theorem count_xs_0_32_32 : xs_0_32_32.length = 32 := rfl
private theorem same1_xs_0_32_32 : xs_1_32_32 = xs_0_32_32 := rfl
private theorem same2_xs_0_32_32 : xs_2_32_32 = xs_0_32_32 := rfl
private theorem count_xs_0_352_32 : xs_0_352_32.length = 32 := rfl
private theorem same1_xs_0_352_32 : xs_1_352_32 = xs_0_352_32 := rfl
private theorem same2_xs_0_352_32 : xs_2_352_32 = xs_0_352_32 := rfl
private theorem count_xs_0_384_1 : xs_0_384_1.length = 1 := rfl
private theorem same1_xs_0_384_1 : xs_1_384_1 = xs_0_384_1 := rfl
private theorem same2_xs_0_384_1 : xs_2_384_1 = xs_0_384_1 := rfl
private theorem count_xs_0_64_32 : xs_0_64_32.length = 32 := rfl
private theorem same1_xs_0_64_32 : xs_1_64_32 = xs_0_64_32 := rfl
private theorem same2_xs_0_64_32 : xs_2_64_32 = xs_0_64_32 := rfl
private theorem count_xs_0_96_32 : xs_0_96_32.length = 32 := rfl
private theorem same1_xs_0_96_32 : xs_1_96_32 = xs_0_96_32 := rfl
private theorem same2_xs_0_96_32 : xs_2_96_32 = xs_0_96_32 := rfl
private theorem count_cols_0_32_96 : cols_0_32_96.length = 64 := slen count_xs_0_32_32 count_xs_0_64_32
private theorem same1_cols_0_32_96 : cols_1_32_96 = cols_0_32_96 := seq' same1_xs_0_32_32 same1_xs_0_64_32
private theorem same2_cols_0_32_96 : cols_2_32_96 = cols_0_32_96 := seq' same2_xs_0_32_32 same2_xs_0_64_32
private theorem count_cols_0_0_96 : cols_0_0_96.length = 96 := slen count_xs_0_0_32 count_cols_0_32_96
private theorem same1_cols_0_0_96 : cols_1_0_96 = cols_0_0_96 := seq' same1_xs_0_0_32 same1_cols_0_32_96
private theorem same2_cols_0_0_96 : cols_2_0_96 = cols_0_0_96 := seq' same2_xs_0_0_32 same2_cols_0_32_96
private theorem count_cols_0_128_192 : cols_0_128_192.length = 64 := slen count_xs_0_128_32 count_xs_0_160_32
private theorem same1_cols_0_128_192 : cols_1_128_192 = cols_0_128_192 := seq' same1_xs_0_128_32 same1_xs_0_160_32
private theorem same2_cols_0_128_192 : cols_2_128_192 = cols_0_128_192 := seq' same2_xs_0_128_32 same2_xs_0_160_32
private theorem count_cols_0_96_192 : cols_0_96_192.length = 96 := slen count_xs_0_96_32 count_cols_0_128_192
private theorem same1_cols_0_96_192 : cols_1_96_192 = cols_0_96_192 := seq' same1_xs_0_96_32 same1_cols_0_128_192
private theorem same2_cols_0_96_192 : cols_2_96_192 = cols_0_96_192 := seq' same2_xs_0_96_32 same2_cols_0_128_192
private theorem count_cols_0_0_192 : cols_0_0_192.length = 192 := slen count_cols_0_0_96 count_cols_0_96_192
private theorem same1_cols_0_0_192 : cols_1_0_192 = cols_0_0_192 := seq' same1_cols_0_0_96 same1_cols_0_96_192
private theorem same2_cols_0_0_192 : cols_2_0_192 = cols_0_0_192 := seq' same2_cols_0_0_96 same2_cols_0_96_192
private theorem count_cols_0_224_288 : cols_0_224_288.length = 64 := slen count_xs_0_224_32 count_xs_0_256_32
private theorem same1_cols_0_224_288 : cols_1_224_288 = cols_0_224_288 := seq' same1_xs_0_224_32 same1_xs_0_256_32
private theorem same2_cols_0_224_288 : cols_2_224_288 = cols_0_224_288 := seq' same2_xs_0_224_32 same2_xs_0_256_32
private theorem count_cols_0_192_288 : cols_0_192_288.length = 96 := slen count_xs_0_192_32 count_cols_0_224_288
private theorem same1_cols_0_192_288 : cols_1_192_288 = cols_0_192_288 := seq' same1_xs_0_192_32 same1_cols_0_224_288
private theorem same2_cols_0_192_288 : cols_2_192_288 = cols_0_192_288 := seq' same2_xs_0_192_32 same2_cols_0_224_288
private theorem count_cols_0_288_352 : cols_0_288_352.length = 64 := slen count_xs_0_288_32 count_xs_0_320_32
private theorem same1_cols_0_288_352 : cols_1_288_352 = cols_0_288_352 := seq' same1_xs_0_288_32 same1_xs_0_320_32
private theorem same2_cols_0_288_352 : cols_2_288_352 = cols_0_288_352 := seq' same2_xs_0_288_32 same2_xs_0_320_32
private theorem count_cols_0_352_385 : cols_0_352_385.length = 33 := slen count_xs_0_352_32 count_xs_0_384_1
private theorem same1_cols_0_352_385 : cols_1_352_385 = cols_0_352_385 := seq' same1_xs_0_352_32 same1_xs_0_384_1
private theorem same2_cols_0_352_385 : cols_2_352_385 = cols_0_352_385 := seq' same2_xs_0_352_32 same2_xs_0_384_1
private theorem count_cols_0_288_385 : cols_0_288_385.length = 97 := slen count_cols_0_288_352 count_cols_0_352_385
private theorem same1_cols_0_288_385 : cols_1_288_385 = cols_0_288_385 := seq' same1_cols_0_288_352 same1_cols_0_352_385
private theorem same2_cols_0_288_385 : cols_2_288_385 = cols_0_288_385 := seq' same2_cols_0_288_352 same2_cols_0_352_385
private theorem count_cols_0_192_385 : cols_0_192_385.length = 193 := slen count_cols_0_192_288 count_cols_0_288_385
private theorem same1_cols_0_192_385 : cols_1_192_385 = cols_0_192_385 := seq' same1_cols_0_192_288 same1_cols_0_288_385
private theorem same2_cols_0_192_385 : cols_2_192_385 = cols_0_192_385 := seq' same2_cols_0_192_288 same2_cols_0_288_385
private theorem count_cols_0_0_385 : cols_0_0_385.length = 385 := slen count_cols_0_0_192 count_cols_0_192_385
private theorem same1_cols_0_0_385 : cols_1_0_385 = cols_0_0_385 := seq' same1_cols_0_0_192 same1_cols_0_192_385
private theorem same2_cols_0_0_385 : cols_2_0_385 = cols_0_0_385 := seq' same2_cols_0_0_192 same2_cols_0_192_385
private theorem counted : (cols_0_0_385.map (bar base)).length = 385 := by
  rw [List.length_map]
  exact count_cols_0_0_385
private theorem sameM1 : (cols_1_0_385.map (bar base)) = (cols_0_0_385.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_385
private theorem sameM2 : (cols_2_0_385.map (bar base)) = (cols_0_0_385.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_385
end B1
namespace B2
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_128_32 : xs_0_128_32.length = 32 := rfl
private theorem same1_xs_0_128_32 : xs_1_128_32 = xs_0_128_32 := rfl
private theorem same2_xs_0_128_32 : xs_2_128_32 = xs_0_128_32 := rfl
private theorem count_xs_0_160_32 : xs_0_160_32.length = 32 := rfl
private theorem same1_xs_0_160_32 : xs_1_160_32 = xs_0_160_32 := rfl
private theorem same2_xs_0_160_32 : xs_2_160_32 = xs_0_160_32 := rfl
private theorem count_xs_0_192_32 : xs_0_192_32.length = 32 := rfl
private theorem same1_xs_0_192_32 : xs_1_192_32 = xs_0_192_32 := rfl
private theorem same2_xs_0_192_32 : xs_2_192_32 = xs_0_192_32 := rfl
private theorem count_xs_0_224_32 : xs_0_224_32.length = 32 := rfl
private theorem same1_xs_0_224_32 : xs_1_224_32 = xs_0_224_32 := rfl
private theorem same2_xs_0_224_32 : xs_2_224_32 = xs_0_224_32 := rfl
private theorem count_xs_0_256_32 : xs_0_256_32.length = 32 := rfl
private theorem same1_xs_0_256_32 : xs_1_256_32 = xs_0_256_32 := rfl
private theorem same2_xs_0_256_32 : xs_2_256_32 = xs_0_256_32 := rfl
private theorem count_xs_0_288_32 : xs_0_288_32.length = 32 := rfl
private theorem same1_xs_0_288_32 : xs_1_288_32 = xs_0_288_32 := rfl
private theorem same2_xs_0_288_32 : xs_2_288_32 = xs_0_288_32 := rfl
private theorem count_xs_0_320_32 : xs_0_320_32.length = 32 := rfl
private theorem same1_xs_0_320_32 : xs_1_320_32 = xs_0_320_32 := rfl
private theorem same2_xs_0_320_32 : xs_2_320_32 = xs_0_320_32 := rfl
private theorem count_xs_0_32_32 : xs_0_32_32.length = 32 := rfl
private theorem same1_xs_0_32_32 : xs_1_32_32 = xs_0_32_32 := rfl
private theorem same2_xs_0_32_32 : xs_2_32_32 = xs_0_32_32 := rfl
private theorem count_xs_0_352_32 : xs_0_352_32.length = 32 := rfl
private theorem same1_xs_0_352_32 : xs_1_352_32 = xs_0_352_32 := rfl
private theorem same2_xs_0_352_32 : xs_2_352_32 = xs_0_352_32 := rfl
private theorem count_xs_0_384_1 : xs_0_384_1.length = 1 := rfl
private theorem same1_xs_0_384_1 : xs_1_384_1 = xs_0_384_1 := rfl
private theorem same2_xs_0_384_1 : xs_2_384_1 = xs_0_384_1 := rfl
private theorem count_xs_0_64_32 : xs_0_64_32.length = 32 := rfl
private theorem same1_xs_0_64_32 : xs_1_64_32 = xs_0_64_32 := rfl
private theorem same2_xs_0_64_32 : xs_2_64_32 = xs_0_64_32 := rfl
private theorem count_xs_0_96_32 : xs_0_96_32.length = 32 := rfl
private theorem same1_xs_0_96_32 : xs_1_96_32 = xs_0_96_32 := rfl
private theorem same2_xs_0_96_32 : xs_2_96_32 = xs_0_96_32 := rfl
private theorem count_cols_0_32_96 : cols_0_32_96.length = 64 := slen count_xs_0_32_32 count_xs_0_64_32
private theorem same1_cols_0_32_96 : cols_1_32_96 = cols_0_32_96 := seq' same1_xs_0_32_32 same1_xs_0_64_32
private theorem same2_cols_0_32_96 : cols_2_32_96 = cols_0_32_96 := seq' same2_xs_0_32_32 same2_xs_0_64_32
private theorem count_cols_0_0_96 : cols_0_0_96.length = 96 := slen count_xs_0_0_32 count_cols_0_32_96
private theorem same1_cols_0_0_96 : cols_1_0_96 = cols_0_0_96 := seq' same1_xs_0_0_32 same1_cols_0_32_96
private theorem same2_cols_0_0_96 : cols_2_0_96 = cols_0_0_96 := seq' same2_xs_0_0_32 same2_cols_0_32_96
private theorem count_cols_0_128_192 : cols_0_128_192.length = 64 := slen count_xs_0_128_32 count_xs_0_160_32
private theorem same1_cols_0_128_192 : cols_1_128_192 = cols_0_128_192 := seq' same1_xs_0_128_32 same1_xs_0_160_32
private theorem same2_cols_0_128_192 : cols_2_128_192 = cols_0_128_192 := seq' same2_xs_0_128_32 same2_xs_0_160_32
private theorem count_cols_0_96_192 : cols_0_96_192.length = 96 := slen count_xs_0_96_32 count_cols_0_128_192
private theorem same1_cols_0_96_192 : cols_1_96_192 = cols_0_96_192 := seq' same1_xs_0_96_32 same1_cols_0_128_192
private theorem same2_cols_0_96_192 : cols_2_96_192 = cols_0_96_192 := seq' same2_xs_0_96_32 same2_cols_0_128_192
private theorem count_cols_0_0_192 : cols_0_0_192.length = 192 := slen count_cols_0_0_96 count_cols_0_96_192
private theorem same1_cols_0_0_192 : cols_1_0_192 = cols_0_0_192 := seq' same1_cols_0_0_96 same1_cols_0_96_192
private theorem same2_cols_0_0_192 : cols_2_0_192 = cols_0_0_192 := seq' same2_cols_0_0_96 same2_cols_0_96_192
private theorem count_cols_0_224_288 : cols_0_224_288.length = 64 := slen count_xs_0_224_32 count_xs_0_256_32
private theorem same1_cols_0_224_288 : cols_1_224_288 = cols_0_224_288 := seq' same1_xs_0_224_32 same1_xs_0_256_32
private theorem same2_cols_0_224_288 : cols_2_224_288 = cols_0_224_288 := seq' same2_xs_0_224_32 same2_xs_0_256_32
private theorem count_cols_0_192_288 : cols_0_192_288.length = 96 := slen count_xs_0_192_32 count_cols_0_224_288
private theorem same1_cols_0_192_288 : cols_1_192_288 = cols_0_192_288 := seq' same1_xs_0_192_32 same1_cols_0_224_288
private theorem same2_cols_0_192_288 : cols_2_192_288 = cols_0_192_288 := seq' same2_xs_0_192_32 same2_cols_0_224_288
private theorem count_cols_0_288_352 : cols_0_288_352.length = 64 := slen count_xs_0_288_32 count_xs_0_320_32
private theorem same1_cols_0_288_352 : cols_1_288_352 = cols_0_288_352 := seq' same1_xs_0_288_32 same1_xs_0_320_32
private theorem same2_cols_0_288_352 : cols_2_288_352 = cols_0_288_352 := seq' same2_xs_0_288_32 same2_xs_0_320_32
private theorem count_cols_0_352_385 : cols_0_352_385.length = 33 := slen count_xs_0_352_32 count_xs_0_384_1
private theorem same1_cols_0_352_385 : cols_1_352_385 = cols_0_352_385 := seq' same1_xs_0_352_32 same1_xs_0_384_1
private theorem same2_cols_0_352_385 : cols_2_352_385 = cols_0_352_385 := seq' same2_xs_0_352_32 same2_xs_0_384_1
private theorem count_cols_0_288_385 : cols_0_288_385.length = 97 := slen count_cols_0_288_352 count_cols_0_352_385
private theorem same1_cols_0_288_385 : cols_1_288_385 = cols_0_288_385 := seq' same1_cols_0_288_352 same1_cols_0_352_385
private theorem same2_cols_0_288_385 : cols_2_288_385 = cols_0_288_385 := seq' same2_cols_0_288_352 same2_cols_0_352_385
private theorem count_cols_0_192_385 : cols_0_192_385.length = 193 := slen count_cols_0_192_288 count_cols_0_288_385
private theorem same1_cols_0_192_385 : cols_1_192_385 = cols_0_192_385 := seq' same1_cols_0_192_288 same1_cols_0_288_385
private theorem same2_cols_0_192_385 : cols_2_192_385 = cols_0_192_385 := seq' same2_cols_0_192_288 same2_cols_0_288_385
private theorem count_cols_0_0_385 : cols_0_0_385.length = 385 := slen count_cols_0_0_192 count_cols_0_192_385
private theorem same1_cols_0_0_385 : cols_1_0_385 = cols_0_0_385 := seq' same1_cols_0_0_192 same1_cols_0_192_385
private theorem same2_cols_0_0_385 : cols_2_0_385 = cols_0_0_385 := seq' same2_cols_0_0_192 same2_cols_0_192_385
private theorem counted : (cols_0_0_385.map (bar base)).length = 385 := by
  rw [List.length_map]
  exact count_cols_0_0_385
private theorem sameM1 : (cols_1_0_385.map (bar base)) = (cols_0_0_385.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_385
private theorem sameM2 : (cols_2_0_385.map (bar base)) = (cols_0_0_385.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_385
end B2
namespace B3
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_128_32 : xs_0_128_32.length = 32 := rfl
private theorem same1_xs_0_128_32 : xs_1_128_32 = xs_0_128_32 := rfl
private theorem same2_xs_0_128_32 : xs_2_128_32 = xs_0_128_32 := rfl
private theorem count_xs_0_160_32 : xs_0_160_32.length = 32 := rfl
private theorem same1_xs_0_160_32 : xs_1_160_32 = xs_0_160_32 := rfl
private theorem same2_xs_0_160_32 : xs_2_160_32 = xs_0_160_32 := rfl
private theorem count_xs_0_192_32 : xs_0_192_32.length = 32 := rfl
private theorem same1_xs_0_192_32 : xs_1_192_32 = xs_0_192_32 := rfl
private theorem same2_xs_0_192_32 : xs_2_192_32 = xs_0_192_32 := rfl
private theorem count_xs_0_224_32 : xs_0_224_32.length = 32 := rfl
private theorem same1_xs_0_224_32 : xs_1_224_32 = xs_0_224_32 := rfl
private theorem same2_xs_0_224_32 : xs_2_224_32 = xs_0_224_32 := rfl
private theorem count_xs_0_256_32 : xs_0_256_32.length = 32 := rfl
private theorem same1_xs_0_256_32 : xs_1_256_32 = xs_0_256_32 := rfl
private theorem same2_xs_0_256_32 : xs_2_256_32 = xs_0_256_32 := rfl
private theorem count_xs_0_288_32 : xs_0_288_32.length = 32 := rfl
private theorem same1_xs_0_288_32 : xs_1_288_32 = xs_0_288_32 := rfl
private theorem same2_xs_0_288_32 : xs_2_288_32 = xs_0_288_32 := rfl
private theorem count_xs_0_320_32 : xs_0_320_32.length = 32 := rfl
private theorem same1_xs_0_320_32 : xs_1_320_32 = xs_0_320_32 := rfl
private theorem same2_xs_0_320_32 : xs_2_320_32 = xs_0_320_32 := rfl
private theorem count_xs_0_32_32 : xs_0_32_32.length = 32 := rfl
private theorem same1_xs_0_32_32 : xs_1_32_32 = xs_0_32_32 := rfl
private theorem same2_xs_0_32_32 : xs_2_32_32 = xs_0_32_32 := rfl
private theorem count_xs_0_352_22 : xs_0_352_22.length = 22 := rfl
private theorem same1_xs_0_352_22 : xs_1_352_22 = xs_0_352_22 := rfl
private theorem same2_xs_0_352_22 : xs_2_352_22 = xs_0_352_22 := rfl
private theorem count_xs_0_64_32 : xs_0_64_32.length = 32 := rfl
private theorem same1_xs_0_64_32 : xs_1_64_32 = xs_0_64_32 := rfl
private theorem same2_xs_0_64_32 : xs_2_64_32 = xs_0_64_32 := rfl
private theorem count_xs_0_96_32 : xs_0_96_32.length = 32 := rfl
private theorem same1_xs_0_96_32 : xs_1_96_32 = xs_0_96_32 := rfl
private theorem same2_xs_0_96_32 : xs_2_96_32 = xs_0_96_32 := rfl
private theorem count_cols_0_32_96 : cols_0_32_96.length = 64 := slen count_xs_0_32_32 count_xs_0_64_32
private theorem same1_cols_0_32_96 : cols_1_32_96 = cols_0_32_96 := seq' same1_xs_0_32_32 same1_xs_0_64_32
private theorem same2_cols_0_32_96 : cols_2_32_96 = cols_0_32_96 := seq' same2_xs_0_32_32 same2_xs_0_64_32
private theorem count_cols_0_0_96 : cols_0_0_96.length = 96 := slen count_xs_0_0_32 count_cols_0_32_96
private theorem same1_cols_0_0_96 : cols_1_0_96 = cols_0_0_96 := seq' same1_xs_0_0_32 same1_cols_0_32_96
private theorem same2_cols_0_0_96 : cols_2_0_96 = cols_0_0_96 := seq' same2_xs_0_0_32 same2_cols_0_32_96
private theorem count_cols_0_128_192 : cols_0_128_192.length = 64 := slen count_xs_0_128_32 count_xs_0_160_32
private theorem same1_cols_0_128_192 : cols_1_128_192 = cols_0_128_192 := seq' same1_xs_0_128_32 same1_xs_0_160_32
private theorem same2_cols_0_128_192 : cols_2_128_192 = cols_0_128_192 := seq' same2_xs_0_128_32 same2_xs_0_160_32
private theorem count_cols_0_96_192 : cols_0_96_192.length = 96 := slen count_xs_0_96_32 count_cols_0_128_192
private theorem same1_cols_0_96_192 : cols_1_96_192 = cols_0_96_192 := seq' same1_xs_0_96_32 same1_cols_0_128_192
private theorem same2_cols_0_96_192 : cols_2_96_192 = cols_0_96_192 := seq' same2_xs_0_96_32 same2_cols_0_128_192
private theorem count_cols_0_0_192 : cols_0_0_192.length = 192 := slen count_cols_0_0_96 count_cols_0_96_192
private theorem same1_cols_0_0_192 : cols_1_0_192 = cols_0_0_192 := seq' same1_cols_0_0_96 same1_cols_0_96_192
private theorem same2_cols_0_0_192 : cols_2_0_192 = cols_0_0_192 := seq' same2_cols_0_0_96 same2_cols_0_96_192
private theorem count_cols_0_224_288 : cols_0_224_288.length = 64 := slen count_xs_0_224_32 count_xs_0_256_32
private theorem same1_cols_0_224_288 : cols_1_224_288 = cols_0_224_288 := seq' same1_xs_0_224_32 same1_xs_0_256_32
private theorem same2_cols_0_224_288 : cols_2_224_288 = cols_0_224_288 := seq' same2_xs_0_224_32 same2_xs_0_256_32
private theorem count_cols_0_192_288 : cols_0_192_288.length = 96 := slen count_xs_0_192_32 count_cols_0_224_288
private theorem same1_cols_0_192_288 : cols_1_192_288 = cols_0_192_288 := seq' same1_xs_0_192_32 same1_cols_0_224_288
private theorem same2_cols_0_192_288 : cols_2_192_288 = cols_0_192_288 := seq' same2_xs_0_192_32 same2_cols_0_224_288
private theorem count_cols_0_320_374 : cols_0_320_374.length = 54 := slen count_xs_0_320_32 count_xs_0_352_22
private theorem same1_cols_0_320_374 : cols_1_320_374 = cols_0_320_374 := seq' same1_xs_0_320_32 same1_xs_0_352_22
private theorem same2_cols_0_320_374 : cols_2_320_374 = cols_0_320_374 := seq' same2_xs_0_320_32 same2_xs_0_352_22
private theorem count_cols_0_288_374 : cols_0_288_374.length = 86 := slen count_xs_0_288_32 count_cols_0_320_374
private theorem same1_cols_0_288_374 : cols_1_288_374 = cols_0_288_374 := seq' same1_xs_0_288_32 same1_cols_0_320_374
private theorem same2_cols_0_288_374 : cols_2_288_374 = cols_0_288_374 := seq' same2_xs_0_288_32 same2_cols_0_320_374
private theorem count_cols_0_192_374 : cols_0_192_374.length = 182 := slen count_cols_0_192_288 count_cols_0_288_374
private theorem same1_cols_0_192_374 : cols_1_192_374 = cols_0_192_374 := seq' same1_cols_0_192_288 same1_cols_0_288_374
private theorem same2_cols_0_192_374 : cols_2_192_374 = cols_0_192_374 := seq' same2_cols_0_192_288 same2_cols_0_288_374
private theorem count_cols_0_0_374 : cols_0_0_374.length = 374 := slen count_cols_0_0_192 count_cols_0_192_374
private theorem same1_cols_0_0_374 : cols_1_0_374 = cols_0_0_374 := seq' same1_cols_0_0_192 same1_cols_0_192_374
private theorem same2_cols_0_0_374 : cols_2_0_374 = cols_0_0_374 := seq' same2_cols_0_0_192 same2_cols_0_192_374
private theorem counted : (cols_0_0_374.map (bar base)).length = 374 := by
  rw [List.length_map]
  exact count_cols_0_0_374
private theorem sameM1 : (cols_1_0_374.map (bar base)) = (cols_0_0_374.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_374
private theorem sameM2 : (cols_2_0_374.map (bar base)) = (cols_0_0_374.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_374
end B3
namespace B4
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_32_28 : xs_0_32_28.length = 28 := rfl
private theorem same1_xs_0_32_28 : xs_1_32_28 = xs_0_32_28 := rfl
private theorem same2_xs_0_32_28 : xs_2_32_28 = xs_0_32_28 := rfl
private theorem count_cols_0_0_60 : cols_0_0_60.length = 60 := slen count_xs_0_0_32 count_xs_0_32_28
private theorem same1_cols_0_0_60 : cols_1_0_60 = cols_0_0_60 := seq' same1_xs_0_0_32 same1_xs_0_32_28
private theorem same2_cols_0_0_60 : cols_2_0_60 = cols_0_0_60 := seq' same2_xs_0_0_32 same2_xs_0_32_28
private theorem counted : (cols_0_0_60.map (bar base)).length = 60 := by
  rw [List.length_map]
  exact count_cols_0_0_60
private theorem sameM1 : (cols_1_0_60.map (bar base)) = (cols_0_0_60.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_60
private theorem sameM2 : (cols_2_0_60.map (bar base)) = (cols_0_0_60.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_60
end B4
namespace B5
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_32_18 : xs_0_32_18.length = 18 := rfl
private theorem same1_xs_0_32_18 : xs_1_32_18 = xs_0_32_18 := rfl
private theorem same2_xs_0_32_18 : xs_2_32_18 = xs_0_32_18 := rfl
private theorem count_cols_0_0_50 : cols_0_0_50.length = 50 := slen count_xs_0_0_32 count_xs_0_32_18
private theorem same1_cols_0_0_50 : cols_1_0_50 = cols_0_0_50 := seq' same1_xs_0_0_32 same1_xs_0_32_18
private theorem same2_cols_0_0_50 : cols_2_0_50 = cols_0_0_50 := seq' same2_xs_0_0_32 same2_xs_0_32_18
private theorem counted : (cols_0_0_50.map (bar base)).length = 50 := by
  rw [List.length_map]
  exact count_cols_0_0_50
private theorem sameM1 : (cols_1_0_50.map (bar base)) = (cols_0_0_50.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_50
private theorem sameM2 : (cols_2_0_50.map (bar base)) = (cols_0_0_50.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_50
end B5
namespace B6
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_32_18 : xs_0_32_18.length = 18 := rfl
private theorem same1_xs_0_32_18 : xs_1_32_18 = xs_0_32_18 := rfl
private theorem same2_xs_0_32_18 : xs_2_32_18 = xs_0_32_18 := rfl
private theorem count_cols_0_0_50 : cols_0_0_50.length = 50 := slen count_xs_0_0_32 count_xs_0_32_18
private theorem same1_cols_0_0_50 : cols_1_0_50 = cols_0_0_50 := seq' same1_xs_0_0_32 same1_xs_0_32_18
private theorem same2_cols_0_0_50 : cols_2_0_50 = cols_0_0_50 := seq' same2_xs_0_0_32 same2_xs_0_32_18
private theorem counted : (cols_0_0_50.map (bar base)).length = 50 := by
  rw [List.length_map]
  exact count_cols_0_0_50
private theorem sameM1 : (cols_1_0_50.map (bar base)) = (cols_0_0_50.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_50
private theorem sameM2 : (cols_2_0_50.map (bar base)) = (cols_0_0_50.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_50
end B6
namespace B7
private theorem count_xs_0_0_32 : xs_0_0_32.length = 32 := rfl
private theorem same1_xs_0_0_32 : xs_1_0_32 = xs_0_0_32 := rfl
private theorem same2_xs_0_0_32 : xs_2_0_32 = xs_0_0_32 := rfl
private theorem count_xs_0_32_17 : xs_0_32_17.length = 17 := rfl
private theorem same1_xs_0_32_17 : xs_1_32_17 = xs_0_32_17 := rfl
private theorem same2_xs_0_32_17 : xs_2_32_17 = xs_0_32_17 := rfl
private theorem count_cols_0_0_49 : cols_0_0_49.length = 49 := slen count_xs_0_0_32 count_xs_0_32_17
private theorem same1_cols_0_0_49 : cols_1_0_49 = cols_0_0_49 := seq' same1_xs_0_0_32 same1_xs_0_32_17
private theorem same2_cols_0_0_49 : cols_2_0_49 = cols_0_0_49 := seq' same2_xs_0_0_32 same2_xs_0_32_17
private theorem counted : (cols_0_0_49.map (bar base)).length = 49 := by
  rw [List.length_map]
  exact count_cols_0_0_49
private theorem sameM1 : (cols_1_0_49.map (bar base)) = (cols_0_0_49.map (bar base)) := congrArg (List.map (bar base)) same1_cols_0_0_49
private theorem sameM2 : (cols_2_0_49.map (bar base)) = (cols_0_0_49.map (bar base)) := congrArg (List.map (bar base)) same2_cols_0_0_49
end B7
private theorem outerSize : outerL0.length = 1539 := slen (slen B0.counted B1.counted) (slen B2.counted B3.counted)
private theorem outerMove1 : outerL1 = outerL0 := seq' (seq' B0.sameM1 B1.sameM1) (seq' B2.sameM1 B3.sameM1)
private theorem outerMove2 : outerL2 = outerL0 := seq' (seq' B0.sameM2 B1.sameM2) (seq' B2.sameM2 B3.sameM2)
private theorem innerSize : innerL0.length = 209 := slen (slen B4.counted B5.counted) (slen B6.counted B7.counted)
private theorem innerMove1 : innerL1 = innerL0 := seq' (seq' B4.sameM1 B5.sameM1) (seq' B6.sameM1 B7.sameM1)
private theorem innerMove2 : innerL2 = innerL0 := seq' (seq' B4.sameM2 B5.sameM2) (seq' B6.sameM2 B7.sameM2)
theorem paid32 : Goal32 :=
  close32 outerS0 innerS0
    (le_of_eq_of_le outerSize (by decide +kernel))
    (le_of_eq_of_le innerSize (by decide +kernel))
    accepted0 (moveTest outerMove1 innerMove1 accepted1)
    (moveTest outerMove2 innerMove2 accepted2)

theorem physical32 (cap : CapChain.PhysicalPrices comparisonU)
    (hp : ∀ n, IntervalOne n) :
    ∀ k : ℕ, k ≤ 4 → RootCover.Band (RootCover.grid 50 11 k) (RootCover.grid 50 11 (k+1)) :=
  grid32 cap hp paid32
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.paid32
#print axioms Thomson.Prism.Route.physical32
