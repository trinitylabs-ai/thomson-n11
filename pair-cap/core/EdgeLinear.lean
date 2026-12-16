import EdgeFinal
import EdgeDirect
import BatchPairVectors

namespace Thomson.FixedRows.B6
open PairEdge PairModel Radix
noncomputable section

def withOne (x : ℕ → ℝ) (j : ℕ) := if j = 0 then 1 else x j
def directPrice (p : Config) (e : Edge) : ℝ :=
    four.value (Dval p e) + three.value (Tval p e) +
    Radix.value (withOne (Dval p e)) directD / denomD +
    Radix.value (withOne (Tval p e)) directT / denomT

def Expanded : Prop :=
  ∀ (p : Config) (e : Edge) (m : ℝ), OnUnitSphere p → NoCollisions p →
    Stationary p → CapChain.IsMaxDot p m → 5667263/10000000 ≤ m →
    m ≤ 29/50 → e ∈ edges → dt p e = m → energy p ≤ 55 → directPrice p e ≤ energy p

def ScalarMap : Prop :=
  ∀ (p : Config) (e : Edge) (m : ℝ), OnUnitSphere p → NoCollisions p →
    Stationary p → CapChain.IsMaxDot p m → 5667263/10000000 ≤ m →
    m ≤ 29/50 → e ∈ edges → dt p e = m → energy p ≤ 55 → account p e ≤ directPrice p e

theorem combine_raw (a : ScalarMap) (b : Expanded) : Contractions := by
  apply all_windows
  intro p e m s c st h l u he hg hE
  exact (a p e m s c st h l u he hg hE).trans (b p e m s c st h l u he hg hE)

end
end Thomson.FixedRows.B6
#print axioms Thomson.FixedRows.B6.combine_raw
