import Seam731
import Price731
namespace Thomson.R731
/-- Every archive-aligned labeling gets both normalized rows. The G724
discrepancy is evaluated on the same labeling as the linear row. -/
def SiteCuts (p : Sites) : Prop :=
  ∀ σ : Equiv.Perm (Fin 11), 0.0000106 ≤ rowValue raw724 (p ∘ σ) ∧
    0.0000106 ≤ rowValue raw726 (p ∘ σ) ∧
    1.70243 ≤ Qdist (p ∘ σ) refCorrected

theorem paid_both (p : Sites)
    (hu : ∀ i, ∑ k, p i k ^ 2 = 1)
    (ha : harmonic2 p ≤ 0.119900252590087)
    (cap : ∀ i j, i ≠ j → (∑ k, p i k*p j k) ≤ 0.566898)
    (far : ¬ sInf (refOrbitSquares p) ≤ (1170599/1600000 : ℝ)^2) :
    SiteCuts p := by
  intro σ
  obtain ⟨hip,hq⟩ := seam731 p hu ha cap far σ
  have h (i) : ∑ k, (p ∘ σ) i k ^ 2 = 1 := hu (σ i)
  exact ⟨paid_row raw724 priced724 _ h hip, paid_row raw726 priced726 _ h hip,hq⟩
end Thomson.R731
#print axioms Thomson.R731.paid_both

namespace Thomson.R731
/-- In order WHOLE, H08_E8_LO, H09_E5_HI, H10_E3_HI, H11_E6_HI, H12_E8_HI.
These are thresholds from the external ledger. Their physical validity is
a separate graph-price obligation. -/
def q724Cost : Fin 6 → ℤ := ![-1686894303886244,-1670186589742867,
  -1635629810626372,-1597726220197447,-1581721540095580,-1263293638669297]

theorem q724Room (p : Sites) (rows : SiteCuts p) (σ : Equiv.Perm (Fin 11)) (i : Fin 6) :
    0.01552446 ≤ Qdist (p ∘ σ) refCorrected + (q724Cost i : ℝ)/10^15 -
        4*(2808102927/10^15) - 5568115070397584965/324518553658426726783156020576256 := by
  have h : -1686894303886244 ≤ q724Cost i := by fin_cases i <;> decide +kernel
  have he : (-1686894303886244:ℝ) ≤ (q724Cost i : ℝ) := by exact_mod_cast h
  linarith only [he,(rows σ).2.2]
end Thomson.R731
#print axioms Thomson.R731.q724Room
