import CapCeil.CapW5Chk

/-! # w5: pure-kernel direct-spec scaled-`ℤ` sparse dual certificate check (`decide +kernel`) -/

namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_w : ℤ := 0x2d413cccfe77992100000000000000000000
def S_tb : ℤ := 0x337296d58fe0c6bf2fda2b0d3cf0000000
def S_w : ℤ := 0xe35fa931a0000
def S_ch : ℤ := 0x20d0496984d6bfaaa6694fcc17acba6a798
def S_uni : ℤ := 0x21f45b0b10e78555ca610bbea1338c5b223b4b749201a38bf6369c0faf544a07c8cf39176a57208650eaf7b070eb4f90e799ea4dc485b7e383096c6667ca9fb67c626358f0a003fa1b613a495147493edbeae54e6c3bb8bf1b53e7bcbdecbf997385c4e5fb88f61f562af9876b6acd5aae1a47f4b6a171f7cac06751c98380d2bb56473f0840e16b74929f2f88649502ffbbb5adb2587ae6186b7f74c67a66513bc7135842490863f4726d52a714a22291e5869700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_row : ℤ := 0x327235b09e28d0372983b8e69527077ed867b04a622ef61474043d09c2dfbcbc7ebef0d824271636d768d228d1ad26b7c743d594c0bfdd6b33937e8ce33ac5c3ea224cafb5ad157752bf6be5246a281ac2d25d158f2ec030b4f8e9ba3578794db7b28b41231af7287d61d2a521bb30d75410806c97804311da3cd1ca59032e0c51308089b0117213e821165b3123c71d913fbb3923918137a4abfe1c2cc7b86a516aa1843e110752a2c3517c81b9088bdc0402fa4e52f5e4a19d8aa20ffa083b54aa3069ab0a1367a060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_lim : ℤ := 0x40000000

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


end Thomson.CapW5
