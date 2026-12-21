import PrismLiteral
import HarmonicRecord
import PairModelIdealChunk
import Stack725Done
import Account725X15B0
import Account725X15B1
import Account725X15B2
import Account725X15B3
import Account725X15B4
import Account725X15B5
namespace Thomson.Radix.Fan.Pay725
set_option maxHeartbeats 26000000
set_option maxRecDepth 35000
namespace H15_0_104
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85002891) ++
  Ideal.unpack 329 24 (prismNat% 85002892) ++
  Ideal.unpack 331 24 (prismNat% 85002893) ++
  Ideal.unpack 333 24 (prismNat% 85002894) ++
  Ideal.unpack 332 24 (prismNat% 85002895) ++
  Ideal.unpack 330 20 (prismNat% 85002896)
theorem paid : balance P15_0.cost P15_52.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 0 104 cost :=
  Passage.glue P15_0.receipt P15_52.receipt paid
end H15_0_104
namespace H15_104_208
def cost : Vec := Ideal.unpack 327 24 (prismNat% 85002897) ++
  Ideal.unpack 327 24 (prismNat% 85002898) ++
  Ideal.unpack 327 24 (prismNat% 85002899) ++
  Ideal.unpack 328 24 (prismNat% 85002900) ++
  Ideal.unpack 330 24 (prismNat% 85002901) ++
  Ideal.unpack 330 24 (prismNat% 85002902) ++
  Ideal.unpack 330 19 (prismNat% 85002903)
theorem paid : balance P15_104.cost P15_156.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 104 208 cost :=
  Passage.glue P15_104.receipt P15_156.receipt paid
end H15_104_208
namespace H15_0_208
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85002904) ++
  Ideal.unpack 328 24 (prismNat% 85002905) ++
  Ideal.unpack 329 24 (prismNat% 85002906) ++
  Ideal.unpack 330 24 (prismNat% 85002907) ++
  Ideal.unpack 331 24 (prismNat% 85002908) ++
  Ideal.unpack 333 24 (prismNat% 85002909) ++
  Ideal.unpack 331 24 (prismNat% 85002910) ++
  Ideal.unpack 331 24 (prismNat% 85002911) ++
  Ideal.unpack 330 24 (prismNat% 85002912) ++
  Ideal.unpack 327 7 0xf3aa1ef5770c3490800c5e3f0d98b0d705bf024d2e952998c8ba12022be5417fe28c9c26cea8006b1c3cea87bd5dc30d242003178fc3662c35c16fc0934ba54a66322e84808af9505ff8a32709b3aa00d5f19cc7d2b5db7f09504806f7a9e37c6f2bb1b580ba3f3d87748e071b5ade18907c6b1135961fe000a6856ead29cbc23765739db87eed6fb108f5e1c04b279742efe386431987d696d11f4178bad85c000346d491a586e3b1e25781b1eb2820970c983a7ea34d9c2e789c1ff9dce0d9e5ef4debf7d1bd3aaf00028d53a5e51491e863a32fa962f1960c6fa23cbb139338b7cf4da2cf73e2964497eb1eb017829a14000d1a3a46d57b28d80b37f774c4f4fc03a8afd58b73b56e56f2ff0bc72b49c0f41d1e2777b6583c08001a33
theorem paid : balance H15_0_104.cost H15_104_208.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 0 208 cost :=
  Passage.glue H15_0_104.receipt H15_104_208.receipt paid
end H15_0_208
namespace H15_208_312
def cost : Vec := Ideal.unpack 327 24 (prismNat% 85002913) ++
  Ideal.unpack 327 24 (prismNat% 85002914) ++
  Ideal.unpack 327 24 (prismNat% 85002915) ++
  Ideal.unpack 327 24 (prismNat% 85002916) ++
  Ideal.unpack 330 24 (prismNat% 85002917) ++
  Ideal.unpack 330 24 (prismNat% 85002918) ++
  Ideal.unpack 328 21 (prismNat% 85002919)
theorem paid : balance P15_208.cost P15_260.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 208 312 cost :=
  Passage.glue P15_208.receipt P15_260.receipt paid
end H15_208_312
namespace H15_312_416
def cost : Vec := Ideal.unpack 327 24 (prismNat% 85002920) ++
  Ideal.unpack 327 24 (prismNat% 85002921) ++
  Ideal.unpack 327 24 (prismNat% 85002922) ++
  Ideal.unpack 330 24 (prismNat% 85002923) ++
  Ideal.unpack 330 24 (prismNat% 85002924) ++
  Ideal.unpack 329 8 0x103b0fa8e374252e3a29dda2daa2fd8b2aaec4b8fa1b8a0fffeeb7dfef478c22f9e22241b67c800dafc1476f2eb34f219f1f699e2f2de8d4bae44b5b19c48befc132b3edad56bbcd6b7237e58ec9be0006ccafe82bb8b1e8d16993fa77f73dbc901fcf4e38f6262554d654f22fb6e0086a98591864cba364000166241cd638a81d414c4eaa51783dd7a25813be08d82ddeedf8c9298162d3e9cdb93c6448a25636d000b08057b0611c121445d3ed765f5199cd1905568b8b73d6a8ca3df62ab4b73a9581c32e29d5584fc000583894dad7b62ab70da041cb939d8dd9af2b32980b2be2420cda30a3e92b896e99c197ec8644b8a0006b24a8e2348ac1beeac5e868692426cee98f3b3bb0920e0289c776299b202d7e5683f8834ef3afcc00354aedbe72facd6213819a88e7a93f5c752d6831c1c31aabedf7fe1bcca616da19f64c8fb6d24926000aa4
theorem paid : balance P15_312.cost P15_364.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 312 416 cost :=
  Passage.glue P15_312.receipt P15_364.receipt paid
end H15_312_416
namespace H15_208_416
def cost : Vec := Ideal.unpack 328 24 (prismNat% 85002925) ++
  Ideal.unpack 328 24 (prismNat% 85002926) ++
  Ideal.unpack 327 24 (prismNat% 85002927) ++
  Ideal.unpack 327 24 (prismNat% 85002928) ++
  Ideal.unpack 328 24 (prismNat% 85002929) ++
  Ideal.unpack 330 24 (prismNat% 85002930) ++
  Ideal.unpack 330 24 (prismNat% 85002931) ++
  Ideal.unpack 330 24 (prismNat% 85002932) ++
  Ideal.unpack 329 24 (prismNat% 85002933) ++
  Ideal.unpack 329 2 0x40ec3ea38dd094b8e8a7768b6a8bf62caabb12e3e86e283fffbadf7fbd1e308be7888906d9f20036bf051dbcbacd3c867c7da678bcb7a352eb912d6c67122fbf04cacfb6b55aef35adc8df963b26f8001b32
theorem paid : balance H15_208_312.cost H15_312_416.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 208 416 cost :=
  Passage.glue H15_208_312.receipt H15_312_416.receipt paid
end H15_208_416
namespace H15_0_416
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85002934) ++
  Ideal.unpack 329 24 (prismNat% 85002935) ++
  Ideal.unpack 329 24 (prismNat% 85002936) ++
  Ideal.unpack 330 24 (prismNat% 85002937) ++
  Ideal.unpack 330 24 (prismNat% 85002938) ++
  Ideal.unpack 331 24 (prismNat% 85002939) ++
  Ideal.unpack 333 24 (prismNat% 85002940) ++
  Ideal.unpack 331 24 (prismNat% 85002941) ++
  Ideal.unpack 331 24 (prismNat% 85002942) ++
  Ideal.unpack 331 24 (prismNat% 85002943) ++
  Ideal.unpack 330 24 (prismNat% 85002944) ++
  Ideal.unpack 329 22 (prismNat% 85002945)
theorem paid : balance H15_0_208.cost H15_208_416.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 0 416 cost :=
  Passage.glue H15_0_208.receipt H15_208_416.receipt paid
end H15_0_416
namespace H15_416_520
def cost : Vec := []
theorem paid : balance P15_416.cost P15_468.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 416 520 cost :=
  Passage.glue P15_416.receipt P15_468.receipt paid
end H15_416_520
namespace H15_520_624
def cost : Vec := []
theorem paid : balance P15_520.cost P15_572.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 520 624 cost :=
  Passage.glue P15_520.receipt P15_572.receipt paid
end H15_520_624
namespace H15_416_624
def cost : Vec := []
theorem paid : balance H15_416_520.cost H15_520_624.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 416 624 cost :=
  Passage.glue H15_416_520.receipt H15_520_624.receipt paid
end H15_416_624
namespace H15_624_728
def cost : Vec := []
theorem paid : balance P15_624.cost P15_676.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 624 728 cost :=
  Passage.glue P15_624.receipt P15_676.receipt paid
end H15_624_728
namespace H15_728_816
def cost : Vec := Ideal.unpack 332 23 (prismNat% 85002946)
theorem paid : balance P15_728.cost P15_780.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 728 816 cost :=
  Passage.glue P15_728.receipt P15_780.receipt paid
end H15_728_816
namespace H15_624_816
def cost : Vec := Ideal.unpack 332 23 (prismNat% 85002946)
theorem paid : balance H15_624_728.cost H15_728_816.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 624 816 cost :=
  Passage.glue H15_624_728.receipt H15_728_816.receipt paid
end H15_624_816
namespace H15_416_816
def cost : Vec := Ideal.unpack 332 23 (prismNat% 85002946)
theorem paid : balance H15_416_624.cost H15_624_816.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 416 816 cost :=
  Passage.glue H15_416_624.receipt H15_624_816.receipt paid
end H15_416_816
namespace H15_0_816
def cost : Vec := Ideal.unpack 330 24 (prismNat% 85002947) ++
  Ideal.unpack 329 24 (prismNat% 85002948) ++
  Ideal.unpack 329 24 (prismNat% 85002949) ++
  Ideal.unpack 330 24 (prismNat% 85002950) ++
  Ideal.unpack 330 24 (prismNat% 85002951) ++
  Ideal.unpack 331 24 (prismNat% 85002952) ++
  Ideal.unpack 333 24 (prismNat% 85002953) ++
  Ideal.unpack 331 24 (prismNat% 85002954) ++
  Ideal.unpack 331 24 (prismNat% 85002955) ++
  Ideal.unpack 331 24 (prismNat% 85002943) ++
  Ideal.unpack 330 24 (prismNat% 85002944) ++
  Ideal.unpack 329 22 (prismNat% 85002945)
theorem paid : balance H15_0_416.cost H15_416_816.cost cost = true := by decide +kernel
theorem receipt : Passage Trace725.result 15 0 816 cost :=
  Passage.glue H15_0_416.receipt H15_416_816.receipt paid
end H15_0_816
namespace M15
def cost := H15_0_816.cost
theorem receipt : Account Trace725.result 15 16 cost :=
  Account.atom H15_0_816.receipt (by decide +kernel)
end M15
end Thomson.Radix.Fan.Pay725
