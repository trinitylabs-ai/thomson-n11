import Mathlib

/-! # High-dot cap window, part 2: sums over ordered triples of eleven sites (Claude, 2026-12-12)

`D Y = Σ_{(e,i,j) distinct} Y(T i e, T j e, T i j)` for a symmetric `T` with `T a a = 1`:
pair terms collect with the factor 9, `D` is invariant under the six permutations of its arguments,
and the full sum over all triples splits into `D` plus pair and diagonal terms. -/

namespace Thomson.CapHigh
open Finset

abbrev T3 := Fin 11 × Fin 11 × Fin 11

def dst (t : T3) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

instance : DecidablePred dst := fun t => by unfold dst; infer_instance

theorem card_dst (e i : Fin 11) :
    (univ.filter (fun j : Fin 11 => e ≠ i ∧ e ≠ j ∧ i ≠ j)).card = if e ≠ i then 9 else 0 := by
  revert e i; decide

theorem card_offdiag : (univ.filter (fun p : Fin 11 × Fin 11 => p.1 ≠ p.2)).card = 110 := by decide

/-- Pair terms in the first two slots. -/
theorem tri_pair (g : Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if dst t then g t.1 t.2.1 else 0) = 9 * ∑ p : Fin 11 × Fin 11, (if p.1 ≠ p.2 then g p.1 p.2 else 0) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [dst]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_dst]
  split_ifs <;> simp

def sw12 : T3 ≃ T3 := ⟨fun t => (t.1, t.2.2, t.2.1), fun t => (t.1, t.2.2, t.2.1), fun _ => rfl, fun _ => rfl⟩
def cyc : T3 ≃ T3 := ⟨fun t => (t.2.1, t.2.2, t.1), fun t => (t.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩
def sw01 : T3 ≃ T3 := ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2), fun _ => rfl, fun _ => rfl⟩

theorem dst_sw12 (t : T3) : dst (sw12 t) ↔ dst t :=
  ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
theorem dst_cyc (t : T3) : dst (cyc t) ↔ dst t :=
  ⟨fun ⟨a, b, c⟩ => ⟨b.symm, c.symm, a⟩, fun ⟨x, y, z⟩ => ⟨z, x.symm, y.symm⟩⟩
theorem dst_sw01 (t : T3) : dst (sw01 t) ↔ dst t :=
  ⟨fun ⟨a, b, c⟩ => ⟨a.symm, c, b⟩, fun ⟨x, y, z⟩ => ⟨x.symm, z, y⟩⟩

theorem sum_dst_equiv (σ : T3 ≃ T3) (hσ : ∀ t, dst (σ t) ↔ dst t) (f g : T3 → ℝ)
    (h : ∀ t, dst t → f t = g (σ t)) :
    ∑ t : T3, (if dst t then f t else 0) = ∑ t : T3, (if dst t then g t else 0) :=
  Fintype.sum_equiv σ _ _ (fun t => by
    by_cases ht : dst t
    · rw [if_pos ht, if_pos ((hσ t).mpr ht), h t ht]
    · rw [if_neg ht, if_neg (fun h' => ht ((hσ t).mp h'))])

theorem tri_pair' (g : Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if dst t then g t.1 t.2.2 else 0) = 9 * ∑ p : Fin 11 × Fin 11, (if p.1 ≠ p.2 then g p.1 p.2 else 0) := by
  rw [← tri_pair]
  exact sum_dst_equiv sw12 dst_sw12 _ _ (fun t _ => rfl)

theorem tri_pair'' (g : Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if dst t then g t.2.1 t.2.2 else 0) = 9 * ∑ p : Fin 11 × Fin 11, (if p.1 ≠ p.2 then g p.1 p.2 else 0) := by
  rw [← tri_pair]
  exact sum_dst_equiv cyc dst_cyc _ _ (fun t _ => rfl)

section sym
variable (T : Fin 11 → Fin 11 → ℝ) (hT : ∀ a b, T a b = T b a) (h1 : ∀ a, T a a = 1)

noncomputable def D (Y : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ t : T3, if dst t then Y (T t.2.1 t.1) (T t.2.2 t.1) (T t.2.1 t.2.2) else 0

include hT in
theorem D_bac (Y : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => Y b a c) = D T Y := by
  unfold D
  exact sum_dst_equiv sw12 dst_sw12 _ _ (fun t _ => by
    show Y _ _ _ = Y _ _ _; simp only [sw12, Equiv.coe_fn_mk]; rw [hT t.2.1 t.2.2])

include hT in
theorem D_acb (Y : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => Y a c b) = D T Y := by
  unfold D
  exact sum_dst_equiv sw01 dst_sw01 _ _ (fun t _ => by
    show Y _ _ _ = Y _ _ _; simp only [sw01, Equiv.coe_fn_mk]
    rw [hT t.2.1 t.1, hT t.2.1 t.2.2, hT t.2.2 t.1])

include hT in
theorem D_cab (Y : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => Y c a b) = D T Y := by
  unfold D
  exact sum_dst_equiv cyc dst_cyc _ _ (fun t _ => by
    show Y _ _ _ = Y _ _ _; simp only [cyc, Equiv.coe_fn_mk]; rw [hT t.2.1 t.2.2, hT t.2.1 t.1])

include hT in
theorem D_bca (Y : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => Y b c a) = D T Y :=
  (D_cab T hT (fun a b c => Y b c a)).symm

include hT in
theorem D_cba (Y : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => Y c b a) = D T Y :=
  (D_bac T hT (fun a b c => Y c b a)).symm.trans (D_cab T hT Y)

theorem D_add (Y Z : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => Y a b c + Z a b c) = D T Y + D T Z := by
  unfold D; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp

theorem D_smul (r : ℝ) (Y : ℝ → ℝ → ℝ → ℝ) : D T (fun a b c => r * Y a b c) = r * D T Y := by
  unfold D; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp

theorem D_const (r : ℝ) : D T (fun _ _ _ => r) = 990 * r := by
  unfold D
  rw [tri_pair (fun _ _ => r), ← Finset.sum_filter, Finset.sum_const, card_offdiag, nsmul_eq_mul]; ring

/-- Pair sum over ordered distinct pairs. -/
noncomputable def PS (g : ℝ → ℝ) : ℝ := ∑ p : Fin 11 × Fin 11, if p.1 ≠ p.2 then g (T p.1 p.2) else 0

include hT in
theorem D_first (g : ℝ → ℝ) : D T (fun a _ _ => g a) = 9 * PS T g := by
  unfold D PS
  calc _ = ∑ t : T3, (if dst t then (fun e i => g (T e i)) t.1 t.2.1 else 0) :=
        Finset.sum_congr rfl (fun t _ => by simp only [hT t.2.1 t.1])
    _ = _ := tri_pair (fun e i => g (T e i))

include hT in
theorem D_second (g : ℝ → ℝ) : D T (fun _ b _ => g b) = 9 * PS T g := by
  unfold D PS
  calc _ = ∑ t : T3, (if dst t then (fun e i => g (T e i)) t.1 t.2.2 else 0) :=
        Finset.sum_congr rfl (fun t _ => by simp only [hT t.2.2 t.1])
    _ = _ := tri_pair' (fun e i => g (T e i))

theorem D_third (g : ℝ → ℝ) : D T (fun _ _ c => g c) = 9 * PS T g := by
  unfold D PS
  exact tri_pair'' (fun i j => g (T i j))

/-- Exactly one of five cases holds for a triple of labels. -/
theorem split5 (e i j : Fin 11) (x : ℝ) :
    x = (if dst (e, i, j) then x else 0) + (if i = j ∧ e ≠ i then x else 0) + (if e = i ∧ e ≠ j then x else 0) +
      (if e = j ∧ e ≠ i then x else 0) + (if e = i ∧ i = j then x else 0) := by
  unfold dst
  by_cases h1 : e = i <;> by_cases h2 : e = j <;> by_cases h3 : i = j <;> simp_all

theorem part_ij (g : Fin 11 → Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1 then g t.1 t.2.1 t.2.2 else 0) =
      ∑ p : Fin 11 × Fin 11, if p.1 ≠ p.2 then g p.1 p.2 p.2 else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : e = i
  · simp [h]
  · have : ∀ j, (if i = j ∧ e ≠ i then g e i j else 0) = if i = j then g e i j else 0 := fun j => by simp [h]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_eq]; simp [h]

theorem part_ei (g : Fin 11 → Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if t.1 = t.2.1 ∧ t.1 ≠ t.2.2 then g t.1 t.2.1 t.2.2 else 0) =
      ∑ p : Fin 11 × Fin 11, if p.1 ≠ p.2 then g p.1 p.1 p.2 else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : e = j
  · simp [h]
  · have : ∀ i, (if e = i ∧ e ≠ j then g e i j else 0) = if e = i then g e i j else 0 := fun i => by simp [h]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_eq]; simp [h]

theorem part_ej (g : Fin 11 → Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if t.1 = t.2.2 ∧ t.1 ≠ t.2.1 then g t.1 t.2.1 t.2.2 else 0) =
      ∑ p : Fin 11 × Fin 11, if p.1 ≠ p.2 then g p.1 p.2 p.1 else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : e = i
  · simp [h]
  · have : ∀ j, (if e = j ∧ e ≠ i then g e i j else 0) = if e = j then g e i j else 0 := fun j => by simp [h]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_ite_eq]; simp [h]

theorem part_all (g : Fin 11 → Fin 11 → Fin 11 → ℝ) :
    ∑ t : T3, (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then g t.1 t.2.1 t.2.2 else 0) = ∑ e : Fin 11, g e e e := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e _
  rw [Fintype.sum_prod_type]
  have : ∀ i, (∑ j : Fin 11, if e = i ∧ i = j then g e i j else 0) = if e = i then g e i i else 0 := by
    intro i
    by_cases h : e = i
    · subst h; simp only [true_and]; rw [Finset.sum_ite_eq]; simp
    · simp [h]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_eq]; simp

include hT h1 in
/-- The full triple sum splits into distinct triples, pairs and the diagonal. -/
theorem full_split (K : ℝ → ℝ → ℝ → ℝ) :
    ∑ t : T3, K (T t.2.1 t.1) (T t.2.2 t.1) (T t.2.1 t.2.2) =
      D T K + PS T (fun a => K a a 1 + K 1 a a + K a 1 a) + 11 * K 1 1 1 := by
  set g : Fin 11 → Fin 11 → Fin 11 → ℝ := fun e i j => K (T i e) (T j e) (T i j) with hg
  have h5 : ∀ t : T3, K (T t.2.1 t.1) (T t.2.2 t.1) (T t.2.1 t.2.2) =
      (if dst t then g t.1 t.2.1 t.2.2 else 0) + (if t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1 then g t.1 t.2.1 t.2.2 else 0) +
      (if t.1 = t.2.1 ∧ t.1 ≠ t.2.2 then g t.1 t.2.1 t.2.2 else 0) +
      (if t.1 = t.2.2 ∧ t.1 ≠ t.2.1 then g t.1 t.2.1 t.2.2 else 0) +
      (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then g t.1 t.2.1 t.2.2 else 0) := fun t => split5 t.1 t.2.1 t.2.2 _
  rw [Finset.sum_congr rfl (fun t _ => h5 t)]
  simp only [Finset.sum_add_distrib]
  rw [part_ij, part_ei, part_ej, part_all]
  unfold D PS
  simp only [hg, h1]
  have e3 : ∀ p : Fin 11 × Fin 11,
      ((if p.1 ≠ p.2 then K (T p.2 p.1) (T p.2 p.1) 1 else 0) + (if p.1 ≠ p.2 then K 1 (T p.2 p.1) (T p.1 p.2) else 0) +
        (if p.1 ≠ p.2 then K (T p.2 p.1) 1 (T p.2 p.1) else 0)) =
      if p.1 ≠ p.2 then K (T p.1 p.2) (T p.1 p.2) 1 + K 1 (T p.1 p.2) (T p.1 p.2) + K (T p.1 p.2) 1 (T p.1 p.2) else 0 := by
    intro p; rw [hT p.2 p.1]; split_ifs <;> simp
  rw [← Finset.sum_congr rfl (fun p _ => e3 p), Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end sym

end Thomson.CapHigh
