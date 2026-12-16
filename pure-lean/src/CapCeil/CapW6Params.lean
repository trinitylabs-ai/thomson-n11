import CapCeil.CapW6Setup

/-! # w6: pure-kernel direct-spec scaled-`ℤ` sparse dual certificate check (`decide +kernel`) -/

namespace Thomson.CapW6
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_w : ℤ := 0x2d413cccfe77992100000000000000000000
def S_tb : ℤ := 0x9bc74f1dd9db2b90211b92286d0000000
def S_w : ℤ := 0xe35fa931a0000
def S_ch : ℤ := 0x1a89ba34110598517fe42d6f91b5998b5f17
def S_uni : ℤ := 0xf8da0a5530c8997a20f90d91b46397431b27251ff4fec3b39ee308a64cebdc8ac135de6308ad46c3d800dece28ab2a60d7238ed352ffab10781f8860bbc3f9ac0ca5197ece6b953fa4a9090faf2a0e408e4c0a72252c22770b817069f6bb1e7afb54ba641f215be5bae0433c899bf9f6b714ca947f484997b685f6a8eb42bc760aaf52ef7b491db28ae9e70a6cfd2d2709c6a456d237900821981c366c920f1c05b8c5ed3fdd8360564cb1a977159e8d760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_row : ℤ := 0x15041c26082dde58342666a45dd05a9f58ae5e213d60484bcf88fb916385355b4c27afbbb6c1aa69cdce13eaa70a3bdb3896a4b3c5725ad6a3fc9cc85ccf04125b319d2e224631be5a342bb33d92186d8adf54b56aef292ca8127e67f23121a35bf575bd02464939e0c8a66f7c39e8daf5c2b15486a867a138250694edab997db28581632aeb02586df45dbe2fdbf596247d91b7a566716df21308a39c240eebfa4b3f294df81269f03ae3b3aa715790628f281e3f60fd2be0f46f971bb7d5060b0efe13c740546bd029c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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


end Thomson.CapW6
