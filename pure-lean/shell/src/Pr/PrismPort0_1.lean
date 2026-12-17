import PrismRunAppend
import PrismThin0_1_0_8
import PrismThin0_1_8_8
import PrismThin0_1_16_16
import PrismThin0_1_32_32
import PrismThin0_1_64_32
import PrismThin0_1_96_32
import PrismThin0_1_128_32
import PrismThin0_1_160_32
import PrismThin0_1_192_32
import PrismThin0_1_224_32
import PrismThin0_1_256_32
import PrismThin0_1_288_32
import PrismThin0_1_320_32
import PrismThin0_1_352_32
import PrismThin0_1_384_11
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_1_8_32 := xs_1_8_8 ++ xs_1_16_16
def mass_1_8_32 := summed target_1_8_8 target_1_16_16
theorem proved_1_8_32 : Run g1 (trace g1 (zeros base)) base cols_1_8_32 mass_1_8_32 :=
  Run.append proof_1_8_8 proof_1_16_16
def cols_1_0_32 := xs_1_0_8 ++ cols_1_8_32
def mass_1_0_32 := summed target_1_0_8 mass_1_8_32
theorem proved_1_0_32 : Run g1 (trace g1 (zeros base)) base cols_1_0_32 mass_1_0_32 :=
  Run.append proof_1_0_8 proved_1_8_32
def cols_1_32_96 := xs_1_32_32 ++ xs_1_64_32
def mass_1_32_96 := summed target_1_32_32 target_1_64_32
theorem proved_1_32_96 : Run g1 (trace g1 (zeros base)) base cols_1_32_96 mass_1_32_96 :=
  Run.append proof_1_32_32 proof_1_64_32
def cols_1_96_160 := xs_1_96_32 ++ xs_1_128_32
def mass_1_96_160 := summed target_1_96_32 target_1_128_32
theorem proved_1_96_160 : Run g1 (trace g1 (zeros base)) base cols_1_96_160 mass_1_96_160 :=
  Run.append proof_1_96_32 proof_1_128_32
def cols_1_32_160 := cols_1_32_96 ++ cols_1_96_160
def mass_1_32_160 := summed mass_1_32_96 mass_1_96_160
theorem proved_1_32_160 : Run g1 (trace g1 (zeros base)) base cols_1_32_160 mass_1_32_160 :=
  Run.append proved_1_32_96 proved_1_96_160
def cols_1_0_160 := cols_1_0_32 ++ cols_1_32_160
def mass_1_0_160 := summed mass_1_0_32 mass_1_32_160
theorem proved_1_0_160 : Run g1 (trace g1 (zeros base)) base cols_1_0_160 mass_1_0_160 :=
  Run.append proved_1_0_32 proved_1_32_160
def cols_1_160_224 := xs_1_160_32 ++ xs_1_192_32
def mass_1_160_224 := summed target_1_160_32 target_1_192_32
theorem proved_1_160_224 : Run g1 (trace g1 (zeros base)) base cols_1_160_224 mass_1_160_224 :=
  Run.append proof_1_160_32 proof_1_192_32
def cols_1_224_288 := xs_1_224_32 ++ xs_1_256_32
def mass_1_224_288 := summed target_1_224_32 target_1_256_32
theorem proved_1_224_288 : Run g1 (trace g1 (zeros base)) base cols_1_224_288 mass_1_224_288 :=
  Run.append proof_1_224_32 proof_1_256_32
def cols_1_160_288 := cols_1_160_224 ++ cols_1_224_288
def mass_1_160_288 := summed mass_1_160_224 mass_1_224_288
theorem proved_1_160_288 : Run g1 (trace g1 (zeros base)) base cols_1_160_288 mass_1_160_288 :=
  Run.append proved_1_160_224 proved_1_224_288
def cols_1_288_352 := xs_1_288_32 ++ xs_1_320_32
def mass_1_288_352 := summed target_1_288_32 target_1_320_32
theorem proved_1_288_352 : Run g1 (trace g1 (zeros base)) base cols_1_288_352 mass_1_288_352 :=
  Run.append proof_1_288_32 proof_1_320_32
def cols_1_352_395 := xs_1_352_32 ++ xs_1_384_11
def mass_1_352_395 := summed target_1_352_32 target_1_384_11
theorem proved_1_352_395 : Run g1 (trace g1 (zeros base)) base cols_1_352_395 mass_1_352_395 :=
  Run.append proof_1_352_32 proof_1_384_11
def cols_1_288_395 := cols_1_288_352 ++ cols_1_352_395
def mass_1_288_395 := summed mass_1_288_352 mass_1_352_395
theorem proved_1_288_395 : Run g1 (trace g1 (zeros base)) base cols_1_288_395 mass_1_288_395 :=
  Run.append proved_1_288_352 proved_1_352_395
def cols_1_160_395 := cols_1_160_288 ++ cols_1_288_395
def mass_1_160_395 := summed mass_1_160_288 mass_1_288_395
theorem proved_1_160_395 : Run g1 (trace g1 (zeros base)) base cols_1_160_395 mass_1_160_395 :=
  Run.append proved_1_160_288 proved_1_288_395
def cols_1_0_395 := cols_1_0_160 ++ cols_1_160_395
def mass_1_0_395 := summed mass_1_0_160 mass_1_160_395
theorem proved_1_0_395 : Run g1 (trace g1 (zeros base)) base cols_1_0_395 mass_1_0_395 :=
  Run.append proved_1_0_160 proved_1_160_395
#print axioms proved_1_0_395
end
end Thomson.Prism.Route.B0
