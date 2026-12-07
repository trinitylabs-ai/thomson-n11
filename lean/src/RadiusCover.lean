import CapChain

namespace Thomson.CoveringRadius

/-- The minimum over the poles of the maximum site height equals the cosine of r degrees. -/
def HasRadius (p : Configuration 11) (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 180 ∧
  (∀ y, dot y y = 1 → ∃ i : Fin 11, Real.cos (r * Real.pi / 180) ≤ dot y (p i)) ∧
  ∃ y, dot y y = 1 ∧ ∀ i : Fin 11, dot y (p i) ≤ Real.cos (r * Real.pi / 180)

/-- Passed external Coulomb inequalities. Each rounded price is rounded down. -/
structure Rows (r en U : ℝ) (st : Prop) : Prop where
  w0 : st → (103/2 : ℝ) ≤ r → r ≤ (207/4 : ℝ) → (3761/20000000 : ℝ) ≤ en - U
  w1 : st → (207/4 : ℝ) ≤ r → r ≤ (52 : ℝ) → (53359/100000000 : ℝ) ≤ en - U
  w2 : st → (52 : ℝ) ≤ r → r ≤ (209/4 : ℝ) → (100559/50000000 : ℝ) ≤ en - U
  w3 : (209/4 : ℝ) ≤ r → r ≤ (105/2 : ℝ) → (2889/4000000 : ℝ) ≤ en - U
  w4 : (105/2 : ℝ) ≤ r → r ≤ (211/4 : ℝ) → (112021/50000000 : ℝ) ≤ en - U
  w5 : (211/4 : ℝ) ≤ r → r ≤ (53 : ℝ) → (1399/1562500 : ℝ) ≤ en - U
  w6 : (53 : ℝ) ≤ r → r ≤ (213/4 : ℝ) → (2231/781250 : ℝ) ≤ en - U
  w7 : (213/4 : ℝ) ≤ r → r ≤ (55 : ℝ) → (83431/50000000 : ℝ) ≤ en - U
  w8 : (55 : ℝ) ≤ r → r ≤ (180 : ℝ) → (28421/12500000 : ℝ) ≤ en - U

theorem tail_lower {r en U : ℝ} {st : Prop} (h : Rows r en U st) (hst : st)
    (lo0 : (103/2 : ℝ) ≤ r) (hi : r ≤ 180) : (1/1000000 : ℝ) ≤ en - U := by
  by_cases h0 : r ≤ (207/4 : ℝ)
  · have hrow := h.w0 hst lo0 h0
    linarith only [hrow]
  have lo1 : (207/4 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : r ≤ (52 : ℝ)
  · have hrow := h.w1 hst lo1 h1
    linarith only [hrow]
  have lo2 : (52 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : r ≤ (209/4 : ℝ)
  · have hrow := h.w2 hst lo2 h2
    linarith only [hrow]
  have lo3 : (209/4 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h2)
  by_cases h3 : r ≤ (105/2 : ℝ)
  · have hrow := h.w3 lo3 h3
    linarith only [hrow]
  have lo4 : (105/2 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h3)
  by_cases h4 : r ≤ (211/4 : ℝ)
  · have hrow := h.w4 lo4 h4
    linarith only [hrow]
  have lo5 : (211/4 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h4)
  by_cases h5 : r ≤ (53 : ℝ)
  · have hrow := h.w5 lo5 h5
    linarith only [hrow]
  have lo6 : (53 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h5)
  by_cases h6 : r ≤ (213/4 : ℝ)
  · have hrow := h.w6 lo6 h6
    linarith only [hrow]
  have lo7 : (213/4 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h6)
  by_cases h7 : r ≤ (55 : ℝ)
  · have hrow := h.w7 lo7 h7
    linarith only [hrow]
  have lo8 : (55 : ℝ) ≤ r := le_of_lt (lt_of_not_ge h7)
  have hrow := h.w8 lo8 hi
  linarith only [hrow]

def PhysicalRows (U : ℝ) : Prop :=
  ∀ (p : Configuration 11) (r : ℝ), OnUnitSphere p → NoCollisions p → HasRadius p r →
    (∀ i j : Fin 11, i < j → dot (p i) (p j) ≤ (283449/500000 : ℝ)) →
    Rows r (energy p) U (Stationary p)

theorem competitive_radius {U r : ℝ} (caps : CapChain.PhysicalPrices U) (rows : PhysicalRows U)
    (p : Configuration 11) (hu : energy p ≤ U) (hs : OnUnitSphere p) (hc : NoCollisions p)
    (st : Stationary p) (hr : HasRadius p r) : r < 103/2 := by
  have hcap := CapChain.pair_cap_of_stationary caps p hs hc st hu
  have useRows := rows p r hs hc hr (fun i j hij => (hcap i j hij).le.trans (by norm_num))
  by_contra! hlarge
  have he := tail_lower useRows st hlarge hr.2.1
  linarith only [he, hu]

#print axioms tail_lower
#print axioms competitive_radius
end Thomson.CoveringRadius
