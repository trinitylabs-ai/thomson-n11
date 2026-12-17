import PrismRunAppend
import PrismSquare0_0_0_8
import PrismThin0_0_8_8
import PrismThin0_0_16_16
import PrismThin0_0_32_32
import PrismThin0_0_64_32
import PrismThin0_0_96_32
import PrismThin0_0_128_32
import PrismThin0_0_160_32
import PrismThin0_0_192_32
import PrismThin0_0_224_32
import PrismThin0_0_256_32
import PrismThin0_0_288_32
import PrismThin0_0_320_32
import PrismThin0_0_352_32
import PrismThin0_0_384_11
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_0_8_32 := xs_0_8_8 ++ xs_0_16_16
def mass_0_8_32 := summed target_0_8_8 target_0_16_16
theorem proved_0_8_32 : Run g0 (trace g0 (zeros base)) base cols_0_8_32 mass_0_8_32 :=
  Run.append proof_0_8_8 proof_0_16_16
def cols_0_0_32 := xs_0_0_8 ++ cols_0_8_32
def mass_0_0_32 := summed target_0_0_8 mass_0_8_32
theorem proved_0_0_32 : Run g0 (trace g0 (zeros base)) base cols_0_0_32 mass_0_0_32 :=
  Run.append proof_0_0_8 proved_0_8_32
def cols_0_32_96 := xs_0_32_32 ++ xs_0_64_32
def mass_0_32_96 := summed target_0_32_32 target_0_64_32
theorem proved_0_32_96 : Run g0 (trace g0 (zeros base)) base cols_0_32_96 mass_0_32_96 :=
  Run.append proof_0_32_32 proof_0_64_32
def cols_0_96_160 := xs_0_96_32 ++ xs_0_128_32
def mass_0_96_160 := summed target_0_96_32 target_0_128_32
theorem proved_0_96_160 : Run g0 (trace g0 (zeros base)) base cols_0_96_160 mass_0_96_160 :=
  Run.append proof_0_96_32 proof_0_128_32
def cols_0_32_160 := cols_0_32_96 ++ cols_0_96_160
def mass_0_32_160 := summed mass_0_32_96 mass_0_96_160
theorem proved_0_32_160 : Run g0 (trace g0 (zeros base)) base cols_0_32_160 mass_0_32_160 :=
  Run.append proved_0_32_96 proved_0_96_160
def cols_0_0_160 := cols_0_0_32 ++ cols_0_32_160
def mass_0_0_160 := summed mass_0_0_32 mass_0_32_160
theorem proved_0_0_160 : Run g0 (trace g0 (zeros base)) base cols_0_0_160 mass_0_0_160 :=
  Run.append proved_0_0_32 proved_0_32_160
def cols_0_160_224 := xs_0_160_32 ++ xs_0_192_32
def mass_0_160_224 := summed target_0_160_32 target_0_192_32
theorem proved_0_160_224 : Run g0 (trace g0 (zeros base)) base cols_0_160_224 mass_0_160_224 :=
  Run.append proof_0_160_32 proof_0_192_32
def cols_0_224_288 := xs_0_224_32 ++ xs_0_256_32
def mass_0_224_288 := summed target_0_224_32 target_0_256_32
theorem proved_0_224_288 : Run g0 (trace g0 (zeros base)) base cols_0_224_288 mass_0_224_288 :=
  Run.append proof_0_224_32 proof_0_256_32
def cols_0_160_288 := cols_0_160_224 ++ cols_0_224_288
def mass_0_160_288 := summed mass_0_160_224 mass_0_224_288
theorem proved_0_160_288 : Run g0 (trace g0 (zeros base)) base cols_0_160_288 mass_0_160_288 :=
  Run.append proved_0_160_224 proved_0_224_288
def cols_0_288_352 := xs_0_288_32 ++ xs_0_320_32
def mass_0_288_352 := summed target_0_288_32 target_0_320_32
theorem proved_0_288_352 : Run g0 (trace g0 (zeros base)) base cols_0_288_352 mass_0_288_352 :=
  Run.append proof_0_288_32 proof_0_320_32
def cols_0_352_395 := xs_0_352_32 ++ xs_0_384_11
def mass_0_352_395 := summed target_0_352_32 target_0_384_11
theorem proved_0_352_395 : Run g0 (trace g0 (zeros base)) base cols_0_352_395 mass_0_352_395 :=
  Run.append proof_0_352_32 proof_0_384_11
def cols_0_288_395 := cols_0_288_352 ++ cols_0_352_395
def mass_0_288_395 := summed mass_0_288_352 mass_0_352_395
theorem proved_0_288_395 : Run g0 (trace g0 (zeros base)) base cols_0_288_395 mass_0_288_395 :=
  Run.append proved_0_288_352 proved_0_352_395
def cols_0_160_395 := cols_0_160_288 ++ cols_0_288_395
def mass_0_160_395 := summed mass_0_160_288 mass_0_288_395
theorem proved_0_160_395 : Run g0 (trace g0 (zeros base)) base cols_0_160_395 mass_0_160_395 :=
  Run.append proved_0_160_288 proved_0_288_395
def cols_0_0_395 := cols_0_0_160 ++ cols_0_160_395
def mass_0_0_395 := summed mass_0_0_160 mass_0_160_395
theorem proved_0_0_395 : Run g0 (trace g0 (zeros base)) base cols_0_0_395 mass_0_0_395 :=
  Run.append proved_0_0_160 proved_0_160_395
#print axioms proved_0_0_395
end
end Thomson.Prism.Route.B0
