import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace P3_12
def v : List UV := [
  bottle 42 (prismNat% 85063075),
  bottle 36 (prismNat% 85063076),
  bottle 36 (prismNat% 85063077),
  bottle 30 (prismNat% 85063078)]
def w : List Nat := [
  (prismNat% 85063079),
  (prismNat% 85063080),
  (prismNat% 85063081),
  (prismNat% 85063082)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063083) ++
  Ideal.unpack 336 25 (prismNat% 85063084) ++
  Ideal.unpack 336 25 (prismNat% 85063085) ++
  Ideal.unpack 338 25 (prismNat% 85063086) ++
  Ideal.unpack 338 25 (prismNat% 85063087) ++
  Ideal.unpack 339 24 (prismNat% 85063088)
theorem matched : tests Trace725.result 3 12 v = true := by decide +kernel
theorem orbit : fits ((all4 3).drop 12) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 12 16 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P3_12
namespace P3_16
def v : List UV := [
  bottle 35 (prismNat% 85063089),
  bottle 35 (prismNat% 85063090),
  bottle 30 (prismNat% 85063091),
  bottle 25 (prismNat% 85063092)]
def w : List Nat := [
  (prismNat% 85063093),
  (prismNat% 85063094),
  (prismNat% 85063095),
  (prismNat% 85063096)]
def cost : Vec := Ideal.unpack 335 25 (prismNat% 85063097) ++
  Ideal.unpack 336 25 (prismNat% 85063098) ++
  Ideal.unpack 336 25 (prismNat% 85063099) ++
  Ideal.unpack 336 25 (prismNat% 85063100) ++
  Ideal.unpack 335 25 (prismNat% 85063101) ++
  Ideal.unpack 334 11 0x997fc8a27f96363e8ab268deac7eb8e94f738a5a74cae6075f1c75c4c734814e71b8e215535910015a05a22ea801d12fa80057fe50f63659cae258416e7436dc55a04b5897be31ab238c687063caf86440056402d1175400e897d4002bff287b1b2ce5712c20b73a1b6e2ad025ac4bdf18d591c6343831e57c3220156a04cbfe4513fcb1b1f4559346f563f5c74a7b9c52d3a657303af8e3ae2639a40a738dc710aa9ac8805568132ff9144ff2c6c7d1564d1bd58fd71d29ee714b4e995cc0ebe38eb898e69029ce371c42aa6b22015540b445d5003a25f5000affca1ec6cb395c4b082dce86db8ab4096b12f7c63564718d0e0c795f0c880545c2d1175400e897d4002bff287b1b2ce5712c20b73a1b6e2ad025ac4bdf18d591c6343831e57c322014dd01407c2555bcb541c72fffa036b6be9edcf72afc19d34d685c8285770dd22607e65018f9bb53a48053271186fb003c014f42e020a4a9d8fbdf371e9da59cf0fcb18f852e0612cca225dabe1159bf4747700046113c34891245df06fb2c0f3b3cfe75533ab14e8daf3e51c4f77cb003152122d6023a2c0a7f381a800514409e1a448922ef837d96079d9e7f3aa99d58a746d79f28e27bbe58018a90916b011d16053f9c0d40142b
theorem matched : tests Trace725.result 3 16 v = true := by decide +kernel
theorem orbit : fits ((all4 3).drop 16) v w = true := by decide +kernel
theorem invoice : paid v w cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 3 16 20 cost :=
  Passage.unit matched orbit invoice (by decide +kernel)
end P3_16
end Thomson.Radix.Fan.Pay725
