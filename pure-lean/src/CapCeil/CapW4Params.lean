import CapCeil.CapW4Setup

/-! # w4: pure-kernel direct-spec scaled-`ℤ` sparse dual certificate check (`decide +kernel`) -/

namespace Thomson.CapW4
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_w : ℤ := 0x2d413cccfe77992100000000000000000000
def S_tb : ℤ := 0x28264385b5fda47cfe9e66c77b6670000000
def S_w : ℤ := 0xe35fa931a0000
def S_ch : ℤ := 0x1ac91c17ad7c37444901343acbc80f51d29b
def S_uni : ℤ := 0x3812d72445fd4ab91584c2c620c468744358ab2d0b736d2688ad43af6d618183ff9330135a1016283c95194c234c42018d4a956cb0f0b540ee0c5531fc0023963fc55ff3f2564770482fbf96986ccd42a737796e7885b1ca71028e8845ea72348219eac7f48a740ebab85277bc44e9752c6b2e47b35f96674f6ae2b13f6cbad6d80ddbe75b74270b23d68be4bf969169f0ac81811a16027f2907fd9f8d27806e148b328d34d3e191750116a34fcbc55045fc29e3611bf14c8a8d592815e1b300071594a0fbf0c423b93de08d09a2238df48c566500727f51351bf289b3c248becab5f9bb5d2f3b442ad0d51a052d7e9a6e1af56bc1e4e975be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_row : ℤ := 0x35d637a2a3f5a415fb9ec46a96779dc4b6ebb61162f725f178d5c7505b1566fcf614576eaccf8104ec392d0687f5bc9d4aa281faab2cd890e0856394b07f39a8cad2d14531d04b9262b30402e315be039ce180cf9f35cc8325edcc95c1bb756b3c51656a30c3aa255aa8ed7320b228a2dcca0d4107f68adc87280b8ab1f76125a2d9cb0a910d4d7d8093c11d30b680d84e0c6554dec1b82299fa5419e15ff44c76f4e0b669b6d3fcbc1757c66c47a1b534866f07ca77cfbf62134b3b038c3d60546d3849b3bba3919de42fe81497573fbf03f8fc95fbfed1ae4099f28dfbf096f49eb993924bca9b82274caf7be2b7843ab88ee789d90f97268cdaf68c43f7efcd37fccbed26438d3c7d2d8b42f593f3ebe47abbdda600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_lim : ℤ := 0x40000000

def specBlks : List SpecBlk := [
  ⟨17, b0L, s0⟩,
  ⟨17, b1L, s1⟩,
  ⟨17, b2L, s2⟩,
  ⟨17, b3L, s3⟩,
  ⟨17, b4L, s4⟩,
  ⟨17, b5L, s5⟩,
  ⟨17, b6L, s6⟩,
  ⟨17, b7L, s7⟩,
  ⟨17, b8L, s8⟩,
  ⟨17, b9L, s9⟩,
  ⟨8, b10L, s10⟩,
  ⟨6, b11L, s11⟩,
  ⟨7, b12L, s12⟩,
  ⟨7, b13L, s13⟩,
  ⟨36, b14L, s14⟩,
  ⟨21, b15L, s15⟩,
  ⟨28, b16L, s16⟩,
  ⟨28, b17L, s17⟩,
  ⟨28, b18L, s18⟩,
  ⟨28, b19L, s19⟩,
  ⟨28, b20L, s20⟩,
  ⟨28, b21L, s21⟩,
  ⟨28, b22L, s22⟩,
  ⟨28, b23L, s23⟩,
  ⟨59, b24L, s24⟩,
  ⟨41, b25L, s25⟩,
  ⟨34, b26L, s26⟩,
  ⟨22, b27L, s27⟩,
  ⟨42, b28L, s28⟩,
  ⟨28, b29L, s29⟩,
  ⟨42, b30L, s30⟩,
  ⟨28, b31L, s31⟩,
  ⟨42, b32L, s32⟩,
  ⟨28, b33L, s33⟩,
  ⟨56, b34L, s34⟩,
  ⟨56, b35L, s35⟩,
  ⟨6, b36L, s36⟩,
  ⟨16, b37L, s37⟩,
  ⟨14, b38L, s38⟩,
  ⟨12, b39L, s39⟩,
  ⟨10, b40L, s40⟩,
  ⟨8, b41L, s41⟩,
  ⟨6, b42L, s42⟩,
  ⟨4, b43L, s43⟩,
  ⟨2, b44L, s44⟩,
  ⟨3, b45L, s45⟩,
  ⟨3, b46L, s46⟩,
  ⟨3, b47L, s47⟩,
  ⟨3, b48L, s48⟩,
  ⟨3, b49L, s49⟩,
  ⟨3, b50L, s50⟩,
  ⟨3, b51L, s51⟩,
  ⟨3, b52L, s52⟩,
  ⟨3, b53L, s53⟩,
  ⟨3, b54L, s54⟩,
  ⟨3, b55L, s55⟩,
  ⟨20, b56L, s56⟩,
  ⟨4, b57L, s57⟩,
  ⟨10, b58L, s58⟩,
  ⟨20, b59L, s59⟩,
  ⟨4, b60L, s60⟩,
  ⟨10, b61L, s61⟩,
  ⟨10, b62L, s62⟩,
  ⟨20, b63L, s63⟩,
  ⟨4, b64L, s64⟩,
  ⟨10, b65L, s65⟩,
  ⟨10, b66L, s66⟩,
  ⟨20, b67L, s67⟩,
  ⟨4, b68L, s68⟩,
  ⟨10, b69L, s69⟩,
  ⟨4, b70L, s70⟩,
  ⟨4, b71L, s71⟩,
  ⟨10, b72L, s72⟩,
  ⟨16, b73L, s73⟩,
  ⟨16, b74L, s74⟩,
  ⟨13, b75L, s75⟩,
  ⟨13, b76L, s76⟩,
  ⟨10, b77L, s77⟩,
  ⟨10, b78L, s78⟩,
  ⟨7, b79L, s79⟩,
  ⟨7, b80L, s80⟩]

def specNNs : List (ℚ × List Part) := []


end Thomson.CapW4
