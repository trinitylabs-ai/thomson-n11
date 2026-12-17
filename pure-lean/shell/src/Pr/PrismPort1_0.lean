import PrismRunAppend
import PrismThin1_0_0_32
import PrismThin1_0_32_32
import PrismThin1_0_64_32
import PrismThin1_0_96_32
import PrismThin1_0_128_32
import PrismThin1_0_160_32
import PrismThin1_0_192_32
import PrismThin1_0_224_32
import PrismThin1_0_256_32
import PrismThin1_0_288_32
import PrismThin1_0_320_32
import PrismThin1_0_352_32
import PrismThin1_0_384_1
namespace Thomson.Prism.Route.B1
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
def cols_0_32_96 := xs_0_32_32 ++ xs_0_64_32
def mass_0_32_96 := summed target_0_32_32 target_0_64_32
theorem proved_0_32_96 : Run g0 (trace g0 (zeros base)) base cols_0_32_96 mass_0_32_96 :=
  Run.append proof_0_32_32 proof_0_64_32
def cols_0_0_96 := xs_0_0_32 ++ cols_0_32_96
def mass_0_0_96 := summed target_0_0_32 mass_0_32_96
theorem proved_0_0_96 : Run g0 (trace g0 (zeros base)) base cols_0_0_96 mass_0_0_96 :=
  Run.append proof_0_0_32 proved_0_32_96
def cols_0_128_192 := xs_0_128_32 ++ xs_0_160_32
def mass_0_128_192 := summed target_0_128_32 target_0_160_32
theorem proved_0_128_192 : Run g0 (trace g0 (zeros base)) base cols_0_128_192 mass_0_128_192 :=
  Run.append proof_0_128_32 proof_0_160_32
def cols_0_96_192 := xs_0_96_32 ++ cols_0_128_192
def mass_0_96_192 := summed target_0_96_32 mass_0_128_192
theorem proved_0_96_192 : Run g0 (trace g0 (zeros base)) base cols_0_96_192 mass_0_96_192 :=
  Run.append proof_0_96_32 proved_0_128_192
def cols_0_0_192 := cols_0_0_96 ++ cols_0_96_192
def mass_0_0_192 := summed mass_0_0_96 mass_0_96_192
theorem proved_0_0_192 : Run g0 (trace g0 (zeros base)) base cols_0_0_192 mass_0_0_192 :=
  Run.append proved_0_0_96 proved_0_96_192
def cols_0_224_288 := xs_0_224_32 ++ xs_0_256_32
def mass_0_224_288 := summed target_0_224_32 target_0_256_32
theorem proved_0_224_288 : Run g0 (trace g0 (zeros base)) base cols_0_224_288 mass_0_224_288 :=
  Run.append proof_0_224_32 proof_0_256_32
def cols_0_192_288 := xs_0_192_32 ++ cols_0_224_288
def mass_0_192_288 := summed target_0_192_32 mass_0_224_288
theorem proved_0_192_288 : Run g0 (trace g0 (zeros base)) base cols_0_192_288 mass_0_192_288 :=
  Run.append proof_0_192_32 proved_0_224_288
def cols_0_288_352 := xs_0_288_32 ++ xs_0_320_32
def mass_0_288_352 := summed target_0_288_32 target_0_320_32
theorem proved_0_288_352 : Run g0 (trace g0 (zeros base)) base cols_0_288_352 mass_0_288_352 :=
  Run.append proof_0_288_32 proof_0_320_32
def cols_0_352_385 := xs_0_352_32 ++ xs_0_384_1
def mass_0_352_385 := summed target_0_352_32 target_0_384_1
theorem proved_0_352_385 : Run g0 (trace g0 (zeros base)) base cols_0_352_385 mass_0_352_385 :=
  Run.append proof_0_352_32 proof_0_384_1
def cols_0_288_385 := cols_0_288_352 ++ cols_0_352_385
def mass_0_288_385 := summed mass_0_288_352 mass_0_352_385
theorem proved_0_288_385 : Run g0 (trace g0 (zeros base)) base cols_0_288_385 mass_0_288_385 :=
  Run.append proved_0_288_352 proved_0_352_385
def cols_0_192_385 := cols_0_192_288 ++ cols_0_288_385
def mass_0_192_385 := summed mass_0_192_288 mass_0_288_385
theorem proved_0_192_385 : Run g0 (trace g0 (zeros base)) base cols_0_192_385 mass_0_192_385 :=
  Run.append proved_0_192_288 proved_0_288_385
def cols_0_0_385 := cols_0_0_192 ++ cols_0_192_385
def mass_0_0_385 := summed mass_0_0_192 mass_0_192_385
theorem proved_0_0_385 : Run g0 (trace g0 (zeros base)) base cols_0_0_385 mass_0_0_385 :=
  Run.append proved_0_0_192 proved_0_192_385
#print axioms proved_0_0_385
end
end Thomson.Prism.Route.B1
