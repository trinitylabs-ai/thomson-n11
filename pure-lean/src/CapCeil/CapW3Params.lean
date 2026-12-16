import CapCeil.CapW3Setup

/-! # w3: pure-kernel direct-spec scaled-`ℤ` sparse dual certificate check (`decide +kernel`) -/

namespace Thomson.CapW3
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def D_w : ℤ := 0x2d413cccfe77992100000000000000000000
def S_tb : ℤ := 0xe41fdb8e6405b2301e3ba4908310000000
def S_w : ℤ := 0xe35fa931a0000
def S_ch : ℤ := 0x22711f9dbc86ed72c53d6273d1528d8388f
def S_uni : ℤ := 0x4d60bd67bcc7141168dda12f0d63e40ed79005042afd4fb6eb3d610fbb95f37ce128e545f7d63681e4501aa339540803a17116f9d67e5facceaee52b7c3916c75908e24942a23b6e430cf6a2ac95b26dd93c631daba4fbc4054b7c1da000b276d4cbcb583adbf4ce9c84d798621f31693c77d6fa1cb0c3f9b2bc24766ad7180ceb164edadbd8ca9ca3aa6ec9271bfe9c08325fd50c46b420a3c1e51076c62b244a48800736db180c05900dd1979ff086a68d89abf8097471bfd23f9f7bd975ba4d6d82fe8573776b026e4e3bcfb2f2247036a2c210394c4ed777f37293f62ef962cbaed193070a52dd96426bd8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_row : ℤ := 0x2525475cbcb935ec892e35451d4599953e5eedf3725891644e2402b57d70bbe6f2eb2f06ad68fa54a0a5b343e0dd05c049e8308201a29434ca9b600b7905579975645b8418d41cb67bce3085f50696ed6a5888714ba3f70c7ded7c87b50dba23d03125c6ee392c50a0308233cd091f13f4b02bdc5d66d7c30e7821d1ca41f3073ebabb9e407239012662e8954cfd9c0e02bc91a079ebc326f4a6ec1809ee06fc182e6deeedfd5b12d722ad81d8c555523be9fcf484603987bec790b581386b09a8e4a36b2d3ac20d39e668c3094481f19a0cac6a20ef602d58e19bddf0ded09af2a3d7a75eed6b984ed99371bac24a4b14f5c0550a153b1af3014b14a4b5c4259546cc2e657fa9acb6b67000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def D_lim : ℤ := 0x20000000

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


end Thomson.CapW3
