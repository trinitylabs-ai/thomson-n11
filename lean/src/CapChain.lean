import HybridRoot
import GlobalGeometry

/-! Closed endpoints and prices are generated from CAP_STATIONARY_CHAIN.json.
The physical validity of the finite external rows remains an explicit hypothesis. -/
namespace Thomson.CapChain

def IsMaxDot (p : Configuration 11) (m : ℝ) : Prop :=
  (∃ i j : Fin 11, i < j ∧ dot (p i) (p j) = m) ∧
  ∀ i j : Fin 11, i < j → dot (p i) (p j) ≤ m

theorem exists_max_dot (p : Configuration 11) : ∃ m, IsMaxDot p m := by
  classical
  let s : Finset (Fin 11 × Fin 11) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hn : s.Nonempty := by
    exact ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  obtain ⟨ij, hij, hmax⟩ := s.exists_max_image (fun ij => dot (p ij.1) (p ij.2)) hn
  refine ⟨dot (p ij.1) (p ij.2), ⟨ij.1, ij.2, (Finset.mem_filter.mp hij).2, rfl⟩, ?_⟩
  intro i j h
  exact hmax (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem max_dot_lt_one (p : Configuration 11) {m : ℝ} (hs : OnUnitSphere p)
    (hc : NoCollisions p) (hm : IsMaxDot p m) : m < 1 := by
  obtain ⟨i, j, hij, heq⟩ := hm.1
  rw [← heq]
  exact dot_lt_one (hs i) (hs j) (hc i j (ne_of_lt hij))

structure Prices (m E U : ℝ) (st : Prop) : Prop where
  w0 : st → (5667263 / 10000000 : ℝ) ≤ m → m ≤ (566727 / 1000000 : ℝ) → (762692719563 / 500000000000000000000 : ℝ) ≤ E - U
  w1 : st → (566727 / 1000000 : ℝ) ≤ m → m ≤ (5667273 / 10000000 : ℝ) → (16127690667779 / 200000000000000000000 : ℝ) ≤ E - U
  w2 : st → (5667273 / 10000000 : ℝ) ≤ m → m ≤ (2267 / 4000 : ℝ) → (108441278190689 / 1000000000000000000000 : ℝ) ≤ E - U
  w3 : st → (2267 / 4000 : ℝ) ≤ m → m ≤ (283449 / 500000 : ℝ) → (2638328224533121 / 1000000000000000000000 : ℝ) ≤ E - U
  w4 : st → (283449 / 500000 : ℝ) ≤ m → m ≤ (11339 / 20000 : ℝ) → (629324951420229 / 250000000000000000000 : ℝ) ≤ E - U
  w5 : st → (11339 / 20000 : ℝ) ≤ m → m ≤ (57 / 100 : ℝ) → (4009671736288761 / 500000000000000000000 : ℝ) ≤ E - U
  w6 : st → (57 / 100 : ℝ) ≤ m → m ≤ (29 / 50 : ℝ) → (45920058220999769 / 125000000000000000000 : ℝ) ≤ E - U
  w7 : (29 / 50 : ℝ) ≤ m → m ≤ (3 / 5 : ℝ) → (4485394535311767 / 62500000000000000000 : ℝ) ≤ E - U
  w8 : (3 / 5 : ℝ) ≤ m → m ≤ (31 / 50 : ℝ) → (1449588558552364123 / 1000000000000000000000 : ℝ) ≤ E - U
  w9 : (31 / 50 : ℝ) ≤ m → m ≤ (16 / 25 : ℝ) → (3042805355757112093 / 500000000000000000000 : ℝ) ≤ E - U
  w10 : (16 / 25 : ℝ) ≤ m → m ≤ (17 / 25 : ℝ) → (1378405789250914119 / 1000000000000000000000 : ℝ) ≤ E - U
  w11 : (17 / 25 : ℝ) ≤ m → m ≤ (18 / 25 : ℝ) → (21366615512211323681 / 1000000000000000000000 : ℝ) ≤ E - U
  w12 : (18 / 25 : ℝ) ≤ m → m ≤ (1023 / 1250 : ℝ) → (59143481874750980369 / 1000000000000000000000 : ℝ) ≤ E - U
  w13 : (1023 / 1250 : ℝ) ≤ m → m < 1 → (1 / 1000000 : ℝ) ≤ E - U

theorem stationary_floor {m E U : ℝ} {st : Prop} (h : Prices m E U st) (hst : st)
    (hl0 : (5667263 / 10000000 : ℝ) ≤ m) (h1 : m < 1) : (762692719563 / 500000000000000000000 : ℝ) ≤ E - U := by
  by_cases stop0 : m ≤ (566727 / 1000000 : ℝ)
  · have hrow := h.w0 hst hl0 stop0
    linarith only [hrow]
  have hl1 : (566727 / 1000000 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop0)
  by_cases stop1 : m ≤ (5667273 / 10000000 : ℝ)
  · have hrow := h.w1 hst hl1 stop1
    linarith only [hrow]
  have hl2 : (5667273 / 10000000 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop1)
  by_cases stop2 : m ≤ (2267 / 4000 : ℝ)
  · have hrow := h.w2 hst hl2 stop2
    linarith only [hrow]
  have hl3 : (2267 / 4000 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop2)
  by_cases stop3 : m ≤ (283449 / 500000 : ℝ)
  · have hrow := h.w3 hst hl3 stop3
    linarith only [hrow]
  have hl4 : (283449 / 500000 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop3)
  by_cases stop4 : m ≤ (11339 / 20000 : ℝ)
  · have hrow := h.w4 hst hl4 stop4
    linarith only [hrow]
  have hl5 : (11339 / 20000 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop4)
  by_cases stop5 : m ≤ (57 / 100 : ℝ)
  · have hrow := h.w5 hst hl5 stop5
    linarith only [hrow]
  have hl6 : (57 / 100 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop5)
  by_cases stop6 : m ≤ (29 / 50 : ℝ)
  · have hrow := h.w6 hst hl6 stop6
    linarith only [hrow]
  have hl7 : (29 / 50 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop6)
  by_cases stop7 : m ≤ (3 / 5 : ℝ)
  · have hrow := h.w7 hl7 stop7
    linarith only [hrow]
  have hl8 : (3 / 5 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop7)
  by_cases stop8 : m ≤ (31 / 50 : ℝ)
  · have hrow := h.w8 hl8 stop8
    linarith only [hrow]
  have hl9 : (31 / 50 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop8)
  by_cases stop9 : m ≤ (16 / 25 : ℝ)
  · have hrow := h.w9 hl9 stop9
    linarith only [hrow]
  have hl10 : (16 / 25 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop9)
  by_cases stop10 : m ≤ (17 / 25 : ℝ)
  · have hrow := h.w10 hl10 stop10
    linarith only [hrow]
  have hl11 : (17 / 25 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop10)
  by_cases stop11 : m ≤ (18 / 25 : ℝ)
  · have hrow := h.w11 hl11 stop11
    linarith only [hrow]
  have hl12 : (18 / 25 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop11)
  by_cases stop12 : m ≤ (1023 / 1250 : ℝ)
  · have hrow := h.w12 hl12 stop12
    linarith only [hrow]
  have hl13 : (1023 / 1250 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop12)
  have hrow := h.w13 hl13 h1
  linarith only [hrow]

theorem unconditional_high_floor {m E U : ℝ} {st : Prop} (h : Prices m E U st)
    (hl7 : (29 / 50 : ℝ) ≤ m) (h1 : m < 1) : (1 / 1000000 : ℝ) ≤ E - U := by
  by_cases stop7 : m ≤ (3 / 5 : ℝ)
  · have hrow := h.w7 hl7 stop7
    linarith only [hrow]
  have hl8 : (3 / 5 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop7)
  by_cases stop8 : m ≤ (31 / 50 : ℝ)
  · have hrow := h.w8 hl8 stop8
    linarith only [hrow]
  have hl9 : (31 / 50 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop8)
  by_cases stop9 : m ≤ (16 / 25 : ℝ)
  · have hrow := h.w9 hl9 stop9
    linarith only [hrow]
  have hl10 : (16 / 25 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop9)
  by_cases stop10 : m ≤ (17 / 25 : ℝ)
  · have hrow := h.w10 hl10 stop10
    linarith only [hrow]
  have hl11 : (17 / 25 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop10)
  by_cases stop11 : m ≤ (18 / 25 : ℝ)
  · have hrow := h.w11 hl11 stop11
    linarith only [hrow]
  have hl12 : (18 / 25 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop11)
  by_cases stop12 : m ≤ (1023 / 1250 : ℝ)
  · have hrow := h.w12 hl12 stop12
    linarith only [hrow]
  have hl13 : (1023 / 1250 : ℝ) ≤ m := le_of_lt (lt_of_not_ge stop12)
  have hrow := h.w13 hl13 h1
  linarith only [hrow]

def PhysicalPrices (U : ℝ) : Prop :=
  ∀ (p : Configuration 11) (m : ℝ), OnUnitSphere p → NoCollisions p →
    IsMaxDot p m → Prices m (energy p) U (Stationary p)

theorem pair_cap_of_stationary {U : ℝ} (prices : PhysicalPrices U)
    (p : Configuration 11) (hs : OnUnitSphere p) (hc : NoCollisions p)
    (st : Stationary p) (hu : energy p ≤ U) :
    ∀ i j : Fin 11, i < j → dot (p i) (p j) < (5667263/10000000 : ℝ) := by
  obtain ⟨m, hm⟩ := exists_max_dot p
  have hlt : m < (5667263/10000000 : ℝ) := by
    by_contra! hh
    have he := stationary_floor (prices p m hs hc hm) st hh (max_dot_lt_one p hs hc hm)
    linarith only [he, hu]
  intro i j hij
  exact lt_of_le_of_lt (hm.2 i j hij) hlt

#print axioms exists_max_dot
#print axioms stationary_floor
#print axioms unconditional_high_floor
#print axioms pair_cap_of_stationary
end Thomson.CapChain
