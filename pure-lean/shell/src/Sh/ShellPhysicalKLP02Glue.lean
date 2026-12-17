import ShellPhysicalKLTotal
import ShellPhysicalKLP02Proof
namespace Thomson.PackedShell.P02
set_option maxRecDepth 9000
set_option maxHeartbeats 7000000

private theorem empty_limit {p : ℕ → Prop} : ∀ i < 0, p i := by omega
private theorem next_limit {p : ℕ → Prop} {n : ℕ} (h : ∀ i < n, p i) (h1 : p n) :
    ∀ i < n+1, p i := by
  intro i hi
  rcases (show i ≤ n by omega).eq_or_lt with rfl|hlt
  · exact h1
  · exact h i hlt

theorem fitP : ∀ i < 21, fitsCheck P i = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit boundedP0) boundedP1) boundedP2) boundedP3) boundedP4) boundedP5) boundedP6) boundedP7) boundedP8) boundedP9) boundedP10) boundedP11) boundedP12) boundedP13) boundedP14) boundedP15) boundedP16) boundedP17) boundedP18) boundedP19) boundedP20)

theorem fitM : ∀ i < 21, fitsCheck M i = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit boundedM0) boundedM1) boundedM2) boundedM3) boundedM4) boundedM5) boundedM6) boundedM7) boundedM8) boundedM9) boundedM10) boundedM11) boundedM12) boundedM13) boundedM14) boundedM15) boundedM16) boundedM17) boundedM18) boundedM19) boundedM20)

theorem signs0 : ∀ i < 21, trial (signed P M 0) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal0_0) seal0_1) seal0_2) seal0_3) seal0_4) seal0_5) seal0_6) seal0_7) seal0_8) seal0_9) seal0_10) seal0_11) seal0_12) seal0_13) seal0_14) seal0_15) seal0_16) seal0_17) seal0_18) seal0_19) seal0_20)

theorem signs1 : ∀ i < 21, trial (signed P M 1) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal1_0) seal1_1) seal1_2) seal1_3) seal1_4) seal1_5) seal1_6) seal1_7) seal1_8) seal1_9) seal1_10) seal1_11) seal1_12) seal1_13) seal1_14) seal1_15) seal1_16) seal1_17) seal1_18) seal1_19) seal1_20)

theorem signs2 : ∀ i < 21, trial (signed P M 2) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal2_0) seal2_1) seal2_2) seal2_3) seal2_4) seal2_5) seal2_6) seal2_7) seal2_8) seal2_9) seal2_10) seal2_11) seal2_12) seal2_13) seal2_14) seal2_15) seal2_16) seal2_17) seal2_18) seal2_19) seal2_20)

theorem signs3 : ∀ i < 21, trial (signed P M 3) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal3_0) seal3_1) seal3_2) seal3_3) seal3_4) seal3_5) seal3_6) seal3_7) seal3_8) seal3_9) seal3_10) seal3_11) seal3_12) seal3_13) seal3_14) seal3_15) seal3_16) seal3_17) seal3_18) seal3_19) seal3_20)

theorem signs4 : ∀ i < 21, trial (signed P M 4) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal4_0) seal4_1) seal4_2) seal4_3) seal4_4) seal4_5) seal4_6) seal4_7) seal4_8) seal4_9) seal4_10) seal4_11) seal4_12) seal4_13) seal4_14) seal4_15) seal4_16) seal4_17) seal4_18) seal4_19) seal4_20)

theorem signs5 : ∀ i < 21, trial (signed P M 5) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal5_0) seal5_1) seal5_2) seal5_3) seal5_4) seal5_5) seal5_6) seal5_7) seal5_8) seal5_9) seal5_10) seal5_11) seal5_12) seal5_13) seal5_14) seal5_15) seal5_16) seal5_17) seal5_18) seal5_19) seal5_20)

theorem signs6 : ∀ i < 21, trial (signed P M 6) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal6_0) seal6_1) seal6_2) seal6_3) seal6_4) seal6_5) seal6_6) seal6_7) seal6_8) seal6_9) seal6_10) seal6_11) seal6_12) seal6_13) seal6_14) seal6_15) seal6_16) seal6_17) seal6_18) seal6_19) seal6_20)

theorem signs7 : ∀ i < 21, trial (signed P M 7) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal7_0) seal7_1) seal7_2) seal7_3) seal7_4) seal7_5) seal7_6) seal7_7) seal7_8) seal7_9) seal7_10) seal7_11) seal7_12) seal7_13) seal7_14) seal7_15) seal7_16) seal7_17) seal7_18) seal7_19) seal7_20)

theorem signs8 : ∀ i < 21, trial (signed P M 8) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal8_0) seal8_1) seal8_2) seal8_3) seal8_4) seal8_5) seal8_6) seal8_7) seal8_8) seal8_9) seal8_10) seal8_11) seal8_12) seal8_13) seal8_14) seal8_15) seal8_16) seal8_17) seal8_18) seal8_19) seal8_20)

theorem signs9 : ∀ i < 21, trial (signed P M 9) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal9_0) seal9_1) seal9_2) seal9_3) seal9_4) seal9_5) seal9_6) seal9_7) seal9_8) seal9_9) seal9_10) seal9_11) seal9_12) seal9_13) seal9_14) seal9_15) seal9_16) seal9_17) seal9_18) seal9_19) seal9_20)

theorem signs10 : ∀ i < 21, trial (signed P M 10) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal10_0) seal10_1) seal10_2) seal10_3) seal10_4) seal10_5) seal10_6) seal10_7) seal10_8) seal10_9) seal10_10) seal10_11) seal10_12) seal10_13) seal10_14) seal10_15) seal10_16) seal10_17) seal10_18) seal10_19) seal10_20)

theorem signs11 : ∀ i < 21, trial (signed P M 11) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal11_0) seal11_1) seal11_2) seal11_3) seal11_4) seal11_5) seal11_6) seal11_7) seal11_8) seal11_9) seal11_10) seal11_11) seal11_12) seal11_13) seal11_14) seal11_15) seal11_16) seal11_17) seal11_18) seal11_19) seal11_20)

theorem signs12 : ∀ i < 21, trial (signed P M 12) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal12_0) seal12_1) seal12_2) seal12_3) seal12_4) seal12_5) seal12_6) seal12_7) seal12_8) seal12_9) seal12_10) seal12_11) seal12_12) seal12_13) seal12_14) seal12_15) seal12_16) seal12_17) seal12_18) seal12_19) seal12_20)

theorem signs13 : ∀ i < 21, trial (signed P M 13) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal13_0) seal13_1) seal13_2) seal13_3) seal13_4) seal13_5) seal13_6) seal13_7) seal13_8) seal13_9) seal13_10) seal13_11) seal13_12) seal13_13) seal13_14) seal13_15) seal13_16) seal13_17) seal13_18) seal13_19) seal13_20)

theorem signs14 : ∀ i < 21, trial (signed P M 14) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal14_0) seal14_1) seal14_2) seal14_3) seal14_4) seal14_5) seal14_6) seal14_7) seal14_8) seal14_9) seal14_10) seal14_11) seal14_12) seal14_13) seal14_14) seal14_15) seal14_16) seal14_17) seal14_18) seal14_19) seal14_20)

theorem signs15 : ∀ i < 21, trial (signed P M 15) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit seal15_0) seal15_1) seal15_2) seal15_3) seal15_4) seal15_5) seal15_6) seal15_7) seal15_8) seal15_9) seal15_10) seal15_11) seal15_12) seal15_13) seal15_14) seal15_15) seal15_16) seal15_17) seal15_18) seal15_19) seal15_20)

theorem all_signs : ∀ f < 16, ∀ i < 21, trial (signed P M f) i guard = true :=
  (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit (next_limit empty_limit signs0) signs1) signs2) signs3) signs4) signs5) signs6) signs7) signs8) signs9) signs10) signs11) signs12) signs13) signs14) signs15)

theorem directed {f : ℕ} (hf : f < 16) {x y z t : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    (guard:ℝ) ≤ price (signed P M f) x y z t :=
  slab_to_real (signed_fit fitP fitM f) (by decide +kernel) (all_signs f hf) hx hy hz ht

end Thomson.PackedShell.P02
#print axioms Thomson.PackedShell.P02.directed
