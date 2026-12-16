import CapCeil.CapW7Setup

/-! # w7: pure-kernel direct-spec scaled-`ℤ` sparse dual certificate check (`decide +kernel`) -/

namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_w : ℤ := 0x2d413cccfe77992100000000000000000000
def S_tb : ℤ := 0x12f94b9f7e149e1d309afb7201a0d0000000
def S_w : ℤ := 0xe35fa931a0000
def S_ch : ℤ := 0xb8401a571c718f9aeb113219e5812dbd978f
def S_uni : ℤ := 0x4f1adc15859d5f67eb44486b4fd25306e704af8fa6218f10450d70f493436adbcdb6be00ff8c8bf40c6ef073bcda25d4a87333361517fe1886a655b5293ad6ba67cfab122e66d39bc8bd111d5751f4c8168a9ac50c5a8cde14dd37817670677bd76bd86214efeb319a35e494dd162c7ee5d47903921ce3744c3385023573c4f26d56903c602a0dc9a855fa4b138c9eb9264c96aa3b085242e6f1450339c8660034f1200b136cea53fb0f32064458951c6fd7ce1e497d500d43eefb399f43a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_row : ℤ := 0xd5c74b816ea1e3af29156a4573da0ae95f614bc6585b026e952d64dc1398019f957b069748219fe2f2d0219ded8fb044bc12ab3e52c1b472a3101f993bcd70ef310e7a2135b11fb9e6142cff6c801a81873285714a18029a8b5a2b579363423c3a5a34540f3255729eda360b99824ad5934d991a71eb467a85b6dfa218235ec1acf82c91e16e7ebbdc83c897126e4aadff4ce290757751c8fe78d36d638158a8f84f7e6f4be86a2ca53c9c757cf3881bf6c8d9de0e3a4ffdfedde153f94ee74e6a45b62976d5b9f28e1e5b6d0136b47d495c600202a200f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_lim : ℤ := 0x20000000

def specBlks : List SpecBlk := [
  ⟨13, b0L, s0⟩,
  ⟨13, b1L, s1⟩,
  ⟨13, b2L, s2⟩,
  ⟨13, b3L, s3⟩,
  ⟨13, b4L, s4⟩,
  ⟨13, b5L, s5⟩,
  ⟨13, b6L, s6⟩,
  ⟨13, b7L, s7⟩,
  ⟨13, b8L, s8⟩,
  ⟨13, b9L, s9⟩,
  ⟨7, b10L, s10⟩,
  ⟨5, b11L, s11⟩,
  ⟨6, b12L, s12⟩,
  ⟨6, b13L, s13⟩,
  ⟨28, b14L, s14⟩,
  ⟨15, b15L, s15⟩,
  ⟨21, b16L, s16⟩,
  ⟨21, b17L, s17⟩,
  ⟨21, b18L, s18⟩,
  ⟨21, b19L, s19⟩,
  ⟨21, b20L, s20⟩,
  ⟨21, b21L, s21⟩,
  ⟨21, b22L, s22⟩,
  ⟨21, b23L, s23⟩,
  ⟨50, b24L, s24⟩,
  ⟨34, b25L, s25⟩,
  ⟨22, b26L, s26⟩,
  ⟨13, b27L, s27⟩,
  ⟨34, b28L, s28⟩,
  ⟨22, b29L, s29⟩,
  ⟨34, b30L, s30⟩,
  ⟨22, b31L, s31⟩,
  ⟨34, b32L, s32⟩,
  ⟨22, b33L, s33⟩,
  ⟨56, b34L, s34⟩,
  ⟨56, b35L, s35⟩,
  ⟨5, b36L, s36⟩,
  ⟨14, b37L, s37⟩,
  ⟨12, b38L, s38⟩,
  ⟨10, b39L, s39⟩,
  ⟨8, b40L, s40⟩,
  ⟨6, b41L, s41⟩,
  ⟨4, b42L, s42⟩,
  ⟨2, b43L, s43⟩,
  ⟨20, b44L, s44⟩,
  ⟨4, b45L, s45⟩,
  ⟨10, b46L, s46⟩,
  ⟨20, b47L, s47⟩,
  ⟨4, b48L, s48⟩,
  ⟨10, b49L, s49⟩,
  ⟨10, b50L, s50⟩,
  ⟨20, b51L, s51⟩,
  ⟨4, b52L, s52⟩,
  ⟨10, b53L, s53⟩,
  ⟨10, b54L, s54⟩,
  ⟨20, b55L, s55⟩,
  ⟨4, b56L, s56⟩,
  ⟨10, b57L, s57⟩,
  ⟨4, b58L, s58⟩,
  ⟨4, b59L, s59⟩,
  ⟨10, b60L, s60⟩,
  ⟨8, b61L, s61⟩,
  ⟨8, b62L, s62⟩,
  ⟨6, b63L, s63⟩,
  ⟨6, b64L, s64⟩,
  ⟨4, b65L, s65⟩,
  ⟨4, b66L, s66⟩,
  ⟨2, b67L, s67⟩,
  ⟨2, b68L, s68⟩]

def specNNs : List (ℚ × List Part) := []


end Thomson.CapW7
