import Price7Proof
import Price8Proof
import Price9Proof
import Price10Proof
import Price11Proof
import Price12Proof
import BatchCoin
namespace Thomson.Radix
open Thomson.DelaunayHandoff Thomson.PairModel Thomson.FixedRows.Unconditional
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
theorem actual7 (h : U7.Blocks) (sc : U7.Scalar) (p : Configuration 11) (m : ℝ)
    (hs : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (ha : (29 / 50) ≤ m) (hb : m ≤ (3 / 5)) :
    (4485394535311767 / 62500000000000000000 : ℝ) ≤ energy p - comparisonU := by
  have hl : (w7.a : ℝ) ≤ m := by
    change (((29 / 50) : ℚ) : ℝ) ≤ m
    push_cast
    exact ha
  have hu : m ≤ w7.b := by
    change m ≤ (((3 / 5) : ℚ) : ℝ)
    push_cast
    exact hb
  have hh := paid validBudget7.1 settled7 validBudget7.2 (U7.assemble h sc).valid p m hs hc hm hl hu
  change ((71766312564988272 : ℤ) : ℝ) / 10^21 ≤ energy p - comparisonU at hh
  norm_num only [Int.cast_ofNat] at hh
  linarith only [hh]

theorem actual8 (h : U8.Blocks) (sc : U8.Scalar) (p : Configuration 11) (m : ℝ)
    (hs : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (ha : (3 / 5) ≤ m) (hb : m ≤ (31 / 50)) :
    (1449588558552364123 / 1000000000000000000000 : ℝ) ≤ energy p - comparisonU := by
  have hl : (w8.a : ℝ) ≤ m := by
    change (((3 / 5) : ℚ) : ℝ) ≤ m
    push_cast
    exact ha
  have hu : m ≤ w8.b := by
    change m ≤ (((31 / 50) : ℚ) : ℝ)
    push_cast
    exact hb
  have hh := paid validBudget8.1 settled8 validBudget8.2 (U8.assemble h sc).valid p m hs hc hm hl hu
  change ((1449588558552364123 : ℤ) : ℝ) / 10^21 ≤ energy p - comparisonU at hh
  norm_num only [Int.cast_ofNat] at hh
  linarith only [hh]

theorem actual9 (h : U9.Blocks) (sc : U9.Scalar) (p : Configuration 11) (m : ℝ)
    (hs : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (ha : (31 / 50) ≤ m) (hb : m ≤ (16 / 25)) :
    (3042805355757112093 / 500000000000000000000 : ℝ) ≤ energy p - comparisonU := by
  have hl : (w9.a : ℝ) ≤ m := by
    change (((31 / 50) : ℚ) : ℝ) ≤ m
    push_cast
    exact ha
  have hu : m ≤ w9.b := by
    change m ≤ (((16 / 25) : ℚ) : ℝ)
    push_cast
    exact hb
  have hh := paid validBudget9.1 settled9 validBudget9.2 (U9.assemble h sc).valid p m hs hc hm hl hu
  change ((6085610711514224186 : ℤ) : ℝ) / 10^21 ≤ energy p - comparisonU at hh
  norm_num only [Int.cast_ofNat] at hh
  linarith only [hh]

theorem actual10 (h : U10.Blocks) (sc : U10.Scalar) (p : Configuration 11) (m : ℝ)
    (hs : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (ha : (16 / 25) ≤ m) (hb : m ≤ (17 / 25)) :
    (1378405789250914119 / 1000000000000000000000 : ℝ) ≤ energy p - comparisonU := by
  have hl : (w10.a : ℝ) ≤ m := by
    change (((16 / 25) : ℚ) : ℝ) ≤ m
    push_cast
    exact ha
  have hu : m ≤ w10.b := by
    change m ≤ (((17 / 25) : ℚ) : ℝ)
    push_cast
    exact hb
  have hh := paid validBudget10.1 U10.receipt (by decide +kernel) (U10.assemble h sc).valid p m hs hc hm hl hu
  change ((1378405789250914119 : ℤ) : ℝ) / 10^21 ≤ energy p - comparisonU at hh
  norm_num only [Int.cast_ofNat] at hh
  linarith only [hh]

theorem actual11 (h : U11.Blocks) (sc : U11.Scalar) (p : Configuration 11) (m : ℝ)
    (hs : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (ha : (17 / 25) ≤ m) (hb : m ≤ (18 / 25)) :
    (21366615512211323681 / 1000000000000000000000 : ℝ) ≤ energy p - comparisonU := by
  have hl : (w11.a : ℝ) ≤ m := by
    change (((17 / 25) : ℚ) : ℝ) ≤ m
    push_cast
    exact ha
  have hu : m ≤ w11.b := by
    change m ≤ (((18 / 25) : ℚ) : ℝ)
    push_cast
    exact hb
  have hh := paid validBudget11.1 U11.receipt (by decide +kernel) (U11.assemble h sc).valid p m hs hc hm hl hu
  change ((21366615512211323681 : ℤ) : ℝ) / 10^21 ≤ energy p - comparisonU at hh
  norm_num only [Int.cast_ofNat] at hh
  linarith only [hh]

theorem actual12 (h : U12.Blocks) (sc : U12.Scalar) (p : Configuration 11) (m : ℝ)
    (hs : OnUnitSphere p) (hc : NoCollisions p) (hm : CapChain.IsMaxDot p m)
    (ha : (18 / 25) ≤ m) (hb : m ≤ (1023 / 1250)) :
    (59143481874750980369 / 1000000000000000000000 : ℝ) ≤ energy p - comparisonU := by
  have hl : (w12.a : ℝ) ≤ m := by
    change (((18 / 25) : ℚ) : ℝ) ≤ m
    push_cast
    exact ha
  have hu : m ≤ w12.b := by
    change m ≤ (((1023 / 1250) : ℚ) : ℝ)
    push_cast
    exact hb
  have hh := paid validBudget12.1 U12.receipt (by decide +kernel) (U12.assemble h sc).valid p m hs hc hm hl hu
  change ((59143481874750980369 : ℤ) : ℝ) / 10^21 ≤ energy p - comparisonU at hh
  norm_num only [Int.cast_ofNat] at hh
  linarith only [hh]

/-- Collect all windows directly on the physical configuration.
The last three unconditional windows use the full lifted price rows. -/
theorem joined (e : FixedRows.B6.Expanded)
    (b7 : U7.Blocks) (s7 : U7.Scalar)
    (b8 : U8.Blocks) (s8 : U8.Scalar)
    (b9 : U9.Blocks) (s9 : U9.Scalar)
    (b10 : U10.Blocks) (s10 : U10.Scalar)
    (b11 : U11.Blocks) (s11 : U11.Scalar)
    (b12 : U12.Blocks) (s12 : U12.Scalar)
    : CapChain.PhysicalPrices comparisonU := by
  intro p m hs hc hm
  have ctr := FixedRows.B6.Coin.to_cap e
  exact ⟨FixedRows.B6.row0 ctr p m hs hc hm,
    FixedRows.B6.row1 ctr p m hs hc hm,
    FixedRows.B6.row2 ctr p m hs hc hm,
    FixedRows.B6.row3 ctr p m hs hc hm,
    FixedRows.B6.row4 ctr p m hs hc hm,
    FixedRows.B6.row5 ctr p m hs hc hm,
    FixedRows.B6.row6 ctr p m hs hc hm,
    actual7 b7 s7 p m hs hc hm,
    actual8 b8 s8 p m hs hc hm,
    actual9 b9 s9 p m hs hc hm,
    actual10 b10 s10 p m hs hc hm,
    actual11 b11 s11 p m hs hc hm,
    actual12 b12 s12 p m hs hc hm,
    PairJoint.high p m hs hc hm⟩
end
end Thomson.Radix
#print axioms Thomson.Radix.joined
