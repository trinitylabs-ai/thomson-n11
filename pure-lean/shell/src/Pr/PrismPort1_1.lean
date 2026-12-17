import PrismRunAppend
import PrismThin1_1_0_32
import PrismThin1_1_32_32
import PrismThin1_1_64_32
import PrismThin1_1_96_32
import PrismThin1_1_128_32
import PrismThin1_1_160_32
import PrismThin1_1_192_32
import PrismThin1_1_224_32
import PrismThin1_1_256_32
import PrismThin1_1_288_32
import PrismThin1_1_320_32
import PrismThin1_1_352_32
import PrismThin1_1_384_1
namespace Thomson.Prism.Route.B1
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_1_32_96 := xs_1_32_32 ++ xs_1_64_32
def mass_1_32_96 := summed target_1_32_32 target_1_64_32
theorem proved_1_32_96 : Run g1 (trace g1 (zeros base)) base cols_1_32_96 mass_1_32_96 :=
  Run.append proof_1_32_32 proof_1_64_32
def cols_1_0_96 := xs_1_0_32 ++ cols_1_32_96
def mass_1_0_96 := summed target_1_0_32 mass_1_32_96
theorem proved_1_0_96 : Run g1 (trace g1 (zeros base)) base cols_1_0_96 mass_1_0_96 :=
  Run.append proof_1_0_32 proved_1_32_96
def cols_1_128_192 := xs_1_128_32 ++ xs_1_160_32
def mass_1_128_192 := summed target_1_128_32 target_1_160_32
theorem proved_1_128_192 : Run g1 (trace g1 (zeros base)) base cols_1_128_192 mass_1_128_192 :=
  Run.append proof_1_128_32 proof_1_160_32
def cols_1_96_192 := xs_1_96_32 ++ cols_1_128_192
def mass_1_96_192 := summed target_1_96_32 mass_1_128_192
theorem proved_1_96_192 : Run g1 (trace g1 (zeros base)) base cols_1_96_192 mass_1_96_192 :=
  Run.append proof_1_96_32 proved_1_128_192
def cols_1_0_192 := cols_1_0_96 ++ cols_1_96_192
def mass_1_0_192 := summed mass_1_0_96 mass_1_96_192
theorem proved_1_0_192 : Run g1 (trace g1 (zeros base)) base cols_1_0_192 mass_1_0_192 :=
  Run.append proved_1_0_96 proved_1_96_192
def cols_1_224_288 := xs_1_224_32 ++ xs_1_256_32
def mass_1_224_288 := summed target_1_224_32 target_1_256_32
theorem proved_1_224_288 : Run g1 (trace g1 (zeros base)) base cols_1_224_288 mass_1_224_288 :=
  Run.append proof_1_224_32 proof_1_256_32
def cols_1_192_288 := xs_1_192_32 ++ cols_1_224_288
def mass_1_192_288 := summed target_1_192_32 mass_1_224_288
theorem proved_1_192_288 : Run g1 (trace g1 (zeros base)) base cols_1_192_288 mass_1_192_288 :=
  Run.append proof_1_192_32 proved_1_224_288
def cols_1_288_352 := xs_1_288_32 ++ xs_1_320_32
def mass_1_288_352 := summed target_1_288_32 target_1_320_32
theorem proved_1_288_352 : Run g1 (trace g1 (zeros base)) base cols_1_288_352 mass_1_288_352 :=
  Run.append proof_1_288_32 proof_1_320_32
def cols_1_352_385 := xs_1_352_32 ++ xs_1_384_1
def mass_1_352_385 := summed target_1_352_32 target_1_384_1
theorem proved_1_352_385 : Run g1 (trace g1 (zeros base)) base cols_1_352_385 mass_1_352_385 :=
  Run.append proof_1_352_32 proof_1_384_1
def cols_1_288_385 := cols_1_288_352 ++ cols_1_352_385
def mass_1_288_385 := summed mass_1_288_352 mass_1_352_385
theorem proved_1_288_385 : Run g1 (trace g1 (zeros base)) base cols_1_288_385 mass_1_288_385 :=
  Run.append proved_1_288_352 proved_1_352_385
def cols_1_192_385 := cols_1_192_288 ++ cols_1_288_385
def mass_1_192_385 := summed mass_1_192_288 mass_1_288_385
theorem proved_1_192_385 : Run g1 (trace g1 (zeros base)) base cols_1_192_385 mass_1_192_385 :=
  Run.append proved_1_192_288 proved_1_288_385
def cols_1_0_385 := cols_1_0_192 ++ cols_1_192_385
def mass_1_0_385 := summed mass_1_0_192 mass_1_192_385
theorem proved_1_0_385 : Run g1 (trace g1 (zeros base)) base cols_1_0_385 mass_1_0_385 :=
  Run.append proved_1_0_192 proved_1_192_385
#print axioms proved_1_0_385
end
end Thomson.Prism.Route.B1
