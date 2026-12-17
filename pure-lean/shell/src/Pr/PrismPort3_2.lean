import PrismRunAppend
import PrismThin3_2_0_32
import PrismThin3_2_32_32
import PrismThin3_2_64_32
import PrismThin3_2_96_32
import PrismThin3_2_128_32
import PrismThin3_2_160_32
import PrismThin3_2_192_32
import PrismThin3_2_224_32
import PrismThin3_2_256_32
import PrismThin3_2_288_32
import PrismThin3_2_320_32
import PrismThin3_2_352_22
namespace Thomson.Prism.Route.B3
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_2_32_96 := xs_2_32_32 ++ xs_2_64_32
def mass_2_32_96 := summed target_2_32_32 target_2_64_32
theorem proved_2_32_96 : Run g2 (trace g2 (zeros base)) base cols_2_32_96 mass_2_32_96 :=
  Run.append proof_2_32_32 proof_2_64_32
def cols_2_0_96 := xs_2_0_32 ++ cols_2_32_96
def mass_2_0_96 := summed target_2_0_32 mass_2_32_96
theorem proved_2_0_96 : Run g2 (trace g2 (zeros base)) base cols_2_0_96 mass_2_0_96 :=
  Run.append proof_2_0_32 proved_2_32_96
def cols_2_128_192 := xs_2_128_32 ++ xs_2_160_32
def mass_2_128_192 := summed target_2_128_32 target_2_160_32
theorem proved_2_128_192 : Run g2 (trace g2 (zeros base)) base cols_2_128_192 mass_2_128_192 :=
  Run.append proof_2_128_32 proof_2_160_32
def cols_2_96_192 := xs_2_96_32 ++ cols_2_128_192
def mass_2_96_192 := summed target_2_96_32 mass_2_128_192
theorem proved_2_96_192 : Run g2 (trace g2 (zeros base)) base cols_2_96_192 mass_2_96_192 :=
  Run.append proof_2_96_32 proved_2_128_192
def cols_2_0_192 := cols_2_0_96 ++ cols_2_96_192
def mass_2_0_192 := summed mass_2_0_96 mass_2_96_192
theorem proved_2_0_192 : Run g2 (trace g2 (zeros base)) base cols_2_0_192 mass_2_0_192 :=
  Run.append proved_2_0_96 proved_2_96_192
def cols_2_224_288 := xs_2_224_32 ++ xs_2_256_32
def mass_2_224_288 := summed target_2_224_32 target_2_256_32
theorem proved_2_224_288 : Run g2 (trace g2 (zeros base)) base cols_2_224_288 mass_2_224_288 :=
  Run.append proof_2_224_32 proof_2_256_32
def cols_2_192_288 := xs_2_192_32 ++ cols_2_224_288
def mass_2_192_288 := summed target_2_192_32 mass_2_224_288
theorem proved_2_192_288 : Run g2 (trace g2 (zeros base)) base cols_2_192_288 mass_2_192_288 :=
  Run.append proof_2_192_32 proved_2_224_288
def cols_2_320_374 := xs_2_320_32 ++ xs_2_352_22
def mass_2_320_374 := summed target_2_320_32 target_2_352_22
theorem proved_2_320_374 : Run g2 (trace g2 (zeros base)) base cols_2_320_374 mass_2_320_374 :=
  Run.append proof_2_320_32 proof_2_352_22
def cols_2_288_374 := xs_2_288_32 ++ cols_2_320_374
def mass_2_288_374 := summed target_2_288_32 mass_2_320_374
theorem proved_2_288_374 : Run g2 (trace g2 (zeros base)) base cols_2_288_374 mass_2_288_374 :=
  Run.append proof_2_288_32 proved_2_320_374
def cols_2_192_374 := cols_2_192_288 ++ cols_2_288_374
def mass_2_192_374 := summed mass_2_192_288 mass_2_288_374
theorem proved_2_192_374 : Run g2 (trace g2 (zeros base)) base cols_2_192_374 mass_2_192_374 :=
  Run.append proved_2_192_288 proved_2_288_374
def cols_2_0_374 := cols_2_0_192 ++ cols_2_192_374
def mass_2_0_374 := summed mass_2_0_192 mass_2_192_374
theorem proved_2_0_374 : Run g2 (trace g2 (zeros base)) base cols_2_0_374 mass_2_0_374 :=
  Run.append proved_2_0_192 proved_2_192_374
#print axioms proved_2_0_374
end
end Thomson.Prism.Route.B3
