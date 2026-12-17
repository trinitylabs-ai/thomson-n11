import PrismRunAppend
import PrismThin0_2_0_8
import PrismThin0_2_8_8
import PrismThin0_2_16_16
import PrismThin0_2_32_32
import PrismThin0_2_64_32
import PrismThin0_2_96_32
import PrismThin0_2_128_32
import PrismThin0_2_160_32
import PrismThin0_2_192_32
import PrismThin0_2_224_32
import PrismThin0_2_256_32
import PrismThin0_2_288_32
import PrismThin0_2_320_32
import PrismThin0_2_352_32
import PrismThin0_2_384_11
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_2_8_32 := xs_2_8_8 ++ xs_2_16_16
def mass_2_8_32 := summed target_2_8_8 target_2_16_16
theorem proved_2_8_32 : Run g2 (trace g2 (zeros base)) base cols_2_8_32 mass_2_8_32 :=
  Run.append proof_2_8_8 proof_2_16_16
def cols_2_0_32 := xs_2_0_8 ++ cols_2_8_32
def mass_2_0_32 := summed target_2_0_8 mass_2_8_32
theorem proved_2_0_32 : Run g2 (trace g2 (zeros base)) base cols_2_0_32 mass_2_0_32 :=
  Run.append proof_2_0_8 proved_2_8_32
def cols_2_32_96 := xs_2_32_32 ++ xs_2_64_32
def mass_2_32_96 := summed target_2_32_32 target_2_64_32
theorem proved_2_32_96 : Run g2 (trace g2 (zeros base)) base cols_2_32_96 mass_2_32_96 :=
  Run.append proof_2_32_32 proof_2_64_32
def cols_2_96_160 := xs_2_96_32 ++ xs_2_128_32
def mass_2_96_160 := summed target_2_96_32 target_2_128_32
theorem proved_2_96_160 : Run g2 (trace g2 (zeros base)) base cols_2_96_160 mass_2_96_160 :=
  Run.append proof_2_96_32 proof_2_128_32
def cols_2_32_160 := cols_2_32_96 ++ cols_2_96_160
def mass_2_32_160 := summed mass_2_32_96 mass_2_96_160
theorem proved_2_32_160 : Run g2 (trace g2 (zeros base)) base cols_2_32_160 mass_2_32_160 :=
  Run.append proved_2_32_96 proved_2_96_160
def cols_2_0_160 := cols_2_0_32 ++ cols_2_32_160
def mass_2_0_160 := summed mass_2_0_32 mass_2_32_160
theorem proved_2_0_160 : Run g2 (trace g2 (zeros base)) base cols_2_0_160 mass_2_0_160 :=
  Run.append proved_2_0_32 proved_2_32_160
def cols_2_160_224 := xs_2_160_32 ++ xs_2_192_32
def mass_2_160_224 := summed target_2_160_32 target_2_192_32
theorem proved_2_160_224 : Run g2 (trace g2 (zeros base)) base cols_2_160_224 mass_2_160_224 :=
  Run.append proof_2_160_32 proof_2_192_32
def cols_2_224_288 := xs_2_224_32 ++ xs_2_256_32
def mass_2_224_288 := summed target_2_224_32 target_2_256_32
theorem proved_2_224_288 : Run g2 (trace g2 (zeros base)) base cols_2_224_288 mass_2_224_288 :=
  Run.append proof_2_224_32 proof_2_256_32
def cols_2_160_288 := cols_2_160_224 ++ cols_2_224_288
def mass_2_160_288 := summed mass_2_160_224 mass_2_224_288
theorem proved_2_160_288 : Run g2 (trace g2 (zeros base)) base cols_2_160_288 mass_2_160_288 :=
  Run.append proved_2_160_224 proved_2_224_288
def cols_2_288_352 := xs_2_288_32 ++ xs_2_320_32
def mass_2_288_352 := summed target_2_288_32 target_2_320_32
theorem proved_2_288_352 : Run g2 (trace g2 (zeros base)) base cols_2_288_352 mass_2_288_352 :=
  Run.append proof_2_288_32 proof_2_320_32
def cols_2_352_395 := xs_2_352_32 ++ xs_2_384_11
def mass_2_352_395 := summed target_2_352_32 target_2_384_11
theorem proved_2_352_395 : Run g2 (trace g2 (zeros base)) base cols_2_352_395 mass_2_352_395 :=
  Run.append proof_2_352_32 proof_2_384_11
def cols_2_288_395 := cols_2_288_352 ++ cols_2_352_395
def mass_2_288_395 := summed mass_2_288_352 mass_2_352_395
theorem proved_2_288_395 : Run g2 (trace g2 (zeros base)) base cols_2_288_395 mass_2_288_395 :=
  Run.append proved_2_288_352 proved_2_352_395
def cols_2_160_395 := cols_2_160_288 ++ cols_2_288_395
def mass_2_160_395 := summed mass_2_160_288 mass_2_288_395
theorem proved_2_160_395 : Run g2 (trace g2 (zeros base)) base cols_2_160_395 mass_2_160_395 :=
  Run.append proved_2_160_288 proved_2_288_395
def cols_2_0_395 := cols_2_0_160 ++ cols_2_160_395
def mass_2_0_395 := summed mass_2_0_160 mass_2_160_395
theorem proved_2_0_395 : Run g2 (trace g2 (zeros base)) base cols_2_0_395 mass_2_0_395 :=
  Run.append proved_2_0_160 proved_2_160_395
#print axioms proved_2_0_395
end
end Thomson.Prism.Route.B0
