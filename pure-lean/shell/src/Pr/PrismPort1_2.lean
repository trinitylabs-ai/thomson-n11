import PrismRunAppend
import PrismThin1_2_0_32
import PrismThin1_2_32_32
import PrismThin1_2_64_32
import PrismThin1_2_96_32
import PrismThin1_2_128_32
import PrismThin1_2_160_32
import PrismThin1_2_192_32
import PrismThin1_2_224_32
import PrismThin1_2_256_32
import PrismThin1_2_288_32
import PrismThin1_2_320_32
import PrismThin1_2_352_32
import PrismThin1_2_384_1
namespace Thomson.Prism.Route.B1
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
def cols_2_288_352 := xs_2_288_32 ++ xs_2_320_32
def mass_2_288_352 := summed target_2_288_32 target_2_320_32
theorem proved_2_288_352 : Run g2 (trace g2 (zeros base)) base cols_2_288_352 mass_2_288_352 :=
  Run.append proof_2_288_32 proof_2_320_32
def cols_2_352_385 := xs_2_352_32 ++ xs_2_384_1
def mass_2_352_385 := summed target_2_352_32 target_2_384_1
theorem proved_2_352_385 : Run g2 (trace g2 (zeros base)) base cols_2_352_385 mass_2_352_385 :=
  Run.append proof_2_352_32 proof_2_384_1
def cols_2_288_385 := cols_2_288_352 ++ cols_2_352_385
def mass_2_288_385 := summed mass_2_288_352 mass_2_352_385
theorem proved_2_288_385 : Run g2 (trace g2 (zeros base)) base cols_2_288_385 mass_2_288_385 :=
  Run.append proved_2_288_352 proved_2_352_385
def cols_2_192_385 := cols_2_192_288 ++ cols_2_288_385
def mass_2_192_385 := summed mass_2_192_288 mass_2_288_385
theorem proved_2_192_385 : Run g2 (trace g2 (zeros base)) base cols_2_192_385 mass_2_192_385 :=
  Run.append proved_2_192_288 proved_2_288_385
def cols_2_0_385 := cols_2_0_192 ++ cols_2_192_385
def mass_2_0_385 := summed mass_2_0_192 mass_2_192_385
theorem proved_2_0_385 : Run g2 (trace g2 (zeros base)) base cols_2_0_385 mass_2_0_385 :=
  Run.append proved_2_0_192 proved_2_192_385
#print axioms proved_2_0_385
end
end Thomson.Prism.Route.B1
