import ShellPhysicalWindowsInt

/- Narrow window thresholds require a tighter pose price than the later
bands. Use the same rows and the degree 13 series, with exact correction. -/
namespace Thomson.Frame33.PoseData
set_option maxHeartbeats 0
set_option maxRecDepth 32000

def extended (m q c d t : Int) : Int :=
  17160 * m^4 * taylor m q c d t -
    m^2 * q^5 * (1716 * c + 156 * d) + q^6 * (13 * c + d)

theorem ext_check : ∀ n (i : Fin 11) (k : Fin 3),
    let r := (pose n).w i
    (extended r.m (score r) (r.c k) (r.d k) (r.t k)).natAbs * (10^15 : Int)
        ≤ 5 * 6227020800 * r.m^13 := by
  decide +kernel

def tightIdx (j : Fin 20) : Fin 8 := ⟨j.val % 4, by omega⟩
def tightLo (j : Fin 20) : Nat := 32 + 2 * (j.val / 4)
def tightPrices : List Int := [
  5063487622855, 5063481485940, 5063488781421, 5063487622855, 4765635409740, 4765629633820, 4765636500155, 4765635409740, 4500877886972, 4500872431936, 4500878916808, 4500877886972, 4263989577128, 4263984409198, 4263990552761, 4263989577128, 4050790098268, 4050785188735, 4050791025120, 4050790098268
]
def tightCost (i : Fin 20) := tightPrices.getD i.val 0
theorem tight_lower : ∀ i, 32 ≤ tightLo i := by decide +kernel

theorem tight_check : ∀ i,
    100 * (10^13 : Int) * mass (pose (tightIdx i)) ≤
      2 * (tightLo i : Int) * (tightCost i - 76) * (pose (tightIdx i)).v^2 := by
  decide +kernel
end Thomson.Frame33.PoseData
#print axioms Thomson.Frame33.PoseData.ext_check
#print axioms Thomson.Frame33.PoseData.tight_check
