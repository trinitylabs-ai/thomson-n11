import CapCeil.Cap3Geom

/-! # Active-triangle `(3, 8)` + `native3` moment semantics, box bounds, and objective (`Cap3Inst`)

Pure-kernel foundation (`0 sorry`, `0 native_decide`, `0 custom axiom`) for `ceilings w6..w1`:
- Pair/group types `0..4`: `0: B (3)`, `1: O (8)`, `2: BB (6)`, `3: BO (24)`, `4: OO (56)`,
  with `BB`'s `j > 0` Chebyshev product reduction (`CommonB c`).
- Chord pseudo-types `5..9`: `5 + g` for `g < 5`.
- Ordered-distinct triple types `10..13`: `10: BBB (6)`, `11: BBO (48)`, `12: BOO (168)`, `13: OOO (336)`,
  with canonical symmetry reductions `sort3`, `BBO` `(0 ↔ 1)`, and `BOO` `(1 ↔ 2)`.
- `momsem3`, `hyp_of3`, `box3`, `obj_eval3`, `energy3`. -/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)
open Thomson.Cap7 (cstOK2 nx_abs2 sh_abs2)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Ordered distinct pairs and triples on `Fin N` -/

def pairsNe (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap (fun i =>
    ((List.finRange N).filter (fun j => j ≠ i)).map (fun j => (i, j)))

def triplesNe (N : ℕ) : List (Fin N × Fin N × Fin N) :=
  (pairsNe N).flatMap (fun p =>
    ((List.finRange N).filter (fun k => decide (k ≠ p.1) && decide (k ≠ p.2))).map
      (fun k => (p.1, p.2, k)))

theorem sum_pairsNe {N : ℕ} (F : Fin N × Fin N → ℝ) :
    ((pairsNe N).map F).sum = ∑ i : Fin N, ∑ j : Fin N, if j ≠ i then F (i, j) else 0 := by
  rw [pairsNe, List.map_flatMap, sum_flatMap', Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro i _
  rw [List.map_map, Thomson.Cap55.PoleCfg.sum_filter_map, Fin.sum_univ_def]
  simp [Function.comp]

theorem sum_triplesNe {N : ℕ} (F : Fin N × Fin N × Fin N → ℝ) :
    ((triplesNe N).map F).sum =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if j ≠ i ∧ k ≠ i ∧ k ≠ j then F (i, j, k) else 0 := by
  rw [triplesNe, List.map_flatMap, sum_flatMap']
  have h1 : ((pairsNe N).map (fun p =>
        ((((List.finRange N).filter (fun k => decide (k ≠ p.1) && decide (k ≠ p.2))).map
          (fun k => (p.1, p.2, k))).map F).sum)) =
      (pairsNe N).map (fun p => ∑ k : Fin N, if k ≠ p.1 ∧ k ≠ p.2 then F (p.1, p.2, k) else 0) := by
    apply List.map_congr_left; intro p _
    rw [List.map_map, Thomson.Cap55.PoleCfg.sum_filter_map, Fin.sum_univ_def]
    apply congrArg List.sum; apply List.map_congr_left; intro k _
    by_cases hk1 : k ≠ p.1 <;> by_cases hk2 : k ≠ p.2 <;> simp [Function.comp, hk1, hk2]
  rw [h1, sum_pairsNe]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hij : j ≠ i
  · rw [if_pos hij]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ≠ i ∧ k ≠ j <;> simp [hij, hk]
  · rw [if_neg hij]
    symm; apply Finset.sum_eq_zero; intro k _
    simp [hij]

theorem len_pairsNe3 : (pairsNe 3).length = 6 := by decide
theorem len_pairsNe8 : (pairsNe 8).length = 56 := by decide
theorem len_triplesNe3 : (triplesNe 3).length = 6 := by decide
theorem len_triplesNe8 : (triplesNe 8).length = 336 := by decide

theorem mem_pairsNe {N : ℕ} {p : Fin N × Fin N} (h : p ∈ pairsNe N) : p.2 ≠ p.1 := by
  simp only [pairsNe, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨i, _, j, ⟨_, hj⟩, rfl⟩ := h
  simpa using hj

theorem mem_triplesNe {N : ℕ} {t : Fin N × Fin N × Fin N} (h : t ∈ triplesNe N) :
    t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 := by
  simp only [triplesNe, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, k, ⟨_, hk1, hk2⟩, rfl⟩ := h
  exact ⟨mem_pairsNe hp, hk1, hk2⟩

theorem card_ne3 (i : Fin 3) : ∑ j : Fin 3, (if j ≠ i then (1 : ℝ) else 0) = 2 := by
  have hc : (univ.filter (fun j : Fin 3 => j ≠ i)).card = 2 := by revert i; decide
  rw [← Finset.sum_filter, Finset.sum_const, hc]; norm_num

theorem card_ne8 (i : Fin 8) : ∑ j : Fin 8, (if j ≠ i then (1 : ℝ) else 0) = 7 := by
  have hc : (univ.filter (fun j : Fin 8 => j ≠ i)).card = 7 := by revert i; decide
  rw [← Finset.sum_filter, Finset.sum_const, hc]; norm_num

theorem card_ne2_3 (i j : Fin 3) (hij : j ≠ i) :
    ∑ k : Fin 3, (if k ≠ i ∧ k ≠ j then (1 : ℝ) else 0) = 1 := by
  have hc : (univ.filter (fun k : Fin 3 => k ≠ i ∧ k ≠ j)).card = if j ≠ i then 1 else 0 := by
    revert i j; decide
  rw [← Finset.sum_filter, Finset.sum_const, hc, if_pos hij]; norm_num

theorem card_ne2_8 (i j : Fin 8) (hij : j ≠ i) :
    ∑ k : Fin 8, (if k ≠ i ∧ k ≠ j then (1 : ℝ) else 0) = 6 := by
  have hc : (univ.filter (fun k : Fin 8 => k ≠ i ∧ k ≠ j)).card = if j ≠ i then 6 else 0 := by
    revert i j; decide
  rw [← Finset.sum_filter, Finset.sum_const, hc, if_pos hij]; norm_num

/-! ## Configuration sample lists, averages, marginals, and symmetries -/

namespace Cfg3
variable (c : Cfg3)

def sB : List (V3 × V3) := (List.finRange 3).map (fun a => (c.y, c.b a))
def sO : List (V3 × V3) := (List.finRange 8).map (fun m => (c.y, c.o m))
def sBB : List (V3 × V3) := (pairsNe 3).map (fun p => (c.b p.1, c.b p.2))
def sBO : List (V3 × V3) :=
  (List.finRange 3).flatMap (fun a => (List.finRange 8).map (fun m => (c.b a, c.o m)))
def sOO : List (V3 × V3) := (pairsNe 8).map (fun p => (c.o p.1, c.o p.2))

def samp (g : ℕ) : List (V3 × V3) :=
  if g = 0 then c.sB else if g = 1 then c.sO else if g = 2 then c.sBB
  else if g = 3 then c.sBO else c.sOO

def sBBB : List (V3 × V3 × V3) := (triplesNe 3).map (fun t => (c.b t.1, c.b t.2.1, c.b t.2.2))
def sBBO : List (V3 × V3 × V3) :=
  (pairsNe 3).flatMap (fun p => (List.finRange 8).map (fun m => (c.b p.1, c.b p.2, c.o m)))
def sBOO : List (V3 × V3 × V3) :=
  (List.finRange 3).flatMap (fun a => (pairsNe 8).map (fun p => (c.b a, c.o p.1, c.o p.2)))
def sOOO : List (V3 × V3 × V3) := (triplesNe 8).map (fun t => (c.o t.1, c.o t.2.1, c.o t.2.2))

def tsamp (tg : ℕ) : List (V3 × V3 × V3) :=
  if tg = 0 then c.sBBB else if tg = 1 then c.sBBO else if tg = 2 then c.sBOO else c.sOOO

theorem len_sB : c.sB.length = 3 := by simp [sB]
theorem len_sO : c.sO.length = 8 := by simp [sO]
theorem len_sBB : c.sBB.length = 6 := by simp [sBB, len_pairsNe3]
theorem len_sBO : c.sBO.length = 24 := by
  simp only [sBO, List.length_flatMap, List.length_map, List.length_finRange]; decide
theorem len_sOO : c.sOO.length = 56 := by simp [sOO, len_pairsNe8]

theorem len_sBBB : c.sBBB.length = 6 := by simp [sBBB, len_triplesNe3]
theorem len_sBBO : c.sBBO.length = 48 := by
  have : ((pairsNe 3).map (fun _ => 8)).sum = 48 := by decide
  simpa [sBBO, List.length_flatMap] using this
theorem len_sBOO : c.sBOO.length = 168 := by
  have : ((List.finRange 3).map (fun _ => (pairsNe 8).length)).sum = 168 := by
    rw [len_pairsNe8]; decide
  simpa [sBOO, List.length_flatMap] using this
theorem len_sOOO : c.sOOO.length = 336 := by simp [sOOO, len_triplesNe8]

theorem samp_ne_nil (g : ℕ) : c.samp g ≠ [] := by
  intro h
  have : (c.samp g).length = 0 := by rw [h]; rfl
  unfold samp at this; split_ifs at this
  · rw [len_sB] at this; omega
  · rw [len_sO] at this; omega
  · rw [len_sBB] at this; omega
  · rw [len_sBO] at this; omega
  · rw [len_sOO] at this; omega

theorem tsamp_ne_nil (tg : ℕ) : c.tsamp tg ≠ [] := by
  intro h
  have : (c.tsamp tg).length = 0 := by rw [h]; rfl
  unfold tsamp at this; split_ifs at this
  · rw [len_sBBB] at this; omega
  · rw [len_sBBO] at this; omega
  · rw [len_sBOO] at this; omega
  · rw [len_sOOO] at this; omega

theorem sum_sB (F : V3 × V3 → ℝ) : (c.sB.map F).sum = ∑ a : Fin 3, F (c.y, c.b a) := by
  rw [sB, List.map_map, Fin.sum_univ_def]; rfl

theorem sum_sO (F : V3 × V3 → ℝ) : (c.sO.map F).sum = ∑ m : Fin 8, F (c.y, c.o m) := by
  rw [sO, List.map_map, Fin.sum_univ_def]; rfl

theorem sum_sBB (F : V3 × V3 → ℝ) :
    (c.sBB.map F).sum = ∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then F (c.b a, c.b a') else 0 := by
  rw [sBB, List.map_map, sum_pairsNe]; rfl

theorem sum_sBO (F : V3 × V3 → ℝ) :
    (c.sBO.map F).sum = ∑ a : Fin 3, ∑ m : Fin 8, F (c.b a, c.o m) := by
  rw [sBO, List.map_flatMap, sum_flatMap', Fin.sum_univ_def]
  congr 1

theorem sum_sOO (F : V3 × V3 → ℝ) :
    (c.sOO.map F).sum = ∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then F (c.o m, c.o m') else 0 := by
  rw [sOO, List.map_map, sum_pairsNe]; rfl

theorem sum_sBBB (F : V3 × V3 × V3 → ℝ) :
    (c.sBBB.map F).sum = ∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      if a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 then F (c.b a0, c.b a1, c.b a2) else 0 := by
  rw [sBBB, List.map_map, sum_triplesNe]; rfl

theorem sum_sBBO (F : V3 × V3 × V3 → ℝ) :
    (c.sBBO.map F).sum = ∑ a0 : Fin 3, ∑ a1 : Fin 3,
      if a1 ≠ a0 then ∑ m : Fin 8, F (c.b a0, c.b a1, c.o m) else 0 := by
  rw [sBBO, List.map_flatMap, sum_flatMap']
  have h1 : ((pairsNe 3).map (fun p => (((List.finRange 8).map (fun m => (c.b p.1, c.b p.2, c.o m))).map F).sum)) =
      (pairsNe 3).map (fun p => ∑ m : Fin 8, F (c.b p.1, c.b p.2, c.o m)) := by
    apply List.map_congr_left; intro p _; rw [List.map_map, Fin.sum_univ_def]; rfl
  rw [h1, sum_pairsNe]

theorem sum_sBOO (F : V3 × V3 × V3 → ℝ) :
    (c.sBOO.map F).sum = ∑ a : Fin 3, ∑ m1 : Fin 8, ∑ m2 : Fin 8,
      if m2 ≠ m1 then F (c.b a, c.o m1, c.o m2) else 0 := by
  rw [sBOO, List.map_flatMap, sum_flatMap', Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro a _
  rw [List.map_map, sum_pairsNe]; rfl

theorem sum_sOOO (F : V3 × V3 × V3 → ℝ) :
    (c.sOOO.map F).sum = ∑ m0 : Fin 8, ∑ m1 : Fin 8, ∑ m2 : Fin 8,
      if m1 ≠ m0 ∧ m2 ≠ m0 ∧ m2 ≠ m1 then F (c.o m0, c.o m1, c.o m2) else 0 := by
  rw [sOOO, List.map_map, sum_triplesNe]; rfl

theorem avg_sB (F : V3 × V3 → ℝ) : avg c.sB F = (∑ a : Fin 3, F (c.y, c.b a)) / 3 := by
  unfold avg; rw [sum_sB, len_sB]; norm_num

theorem avg_sO (F : V3 × V3 → ℝ) : avg c.sO F = (∑ m : Fin 8, F (c.y, c.o m)) / 8 := by
  unfold avg; rw [sum_sO, len_sO]; norm_num

theorem avg_sBB (F : V3 × V3 → ℝ) :
    avg c.sBB F = (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then F (c.b a, c.b a') else 0) / 6 := by
  unfold avg; rw [sum_sBB, len_sBB]; norm_num

theorem avg_sBO (F : V3 × V3 → ℝ) :
    avg c.sBO F = (∑ a : Fin 3, ∑ m : Fin 8, F (c.b a, c.o m)) / 24 := by
  unfold avg; rw [sum_sBO, len_sBO]; norm_num

theorem avg_sOO (F : V3 × V3 → ℝ) :
    avg c.sOO F = (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then F (c.o m, c.o m') else 0) / 56 := by
  unfold avg; rw [sum_sOO, len_sOO]; norm_num

theorem avg_sBBB (F : V3 × V3 × V3 → ℝ) :
    avg c.sBBB F = (∑ a0 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      if a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 then F (c.b a0, c.b a1, c.b a2) else 0) / 6 := by
  unfold avg; rw [sum_sBBB, len_sBBB]; norm_num

theorem avg_sBBO (F : V3 × V3 × V3 → ℝ) :
    avg c.sBBO F = (∑ a0 : Fin 3, ∑ a1 : Fin 3,
      if a1 ≠ a0 then ∑ m : Fin 8, F (c.b a0, c.b a1, c.o m) else 0) / 48 := by
  unfold avg; rw [sum_sBBO, len_sBBO]; norm_num

theorem avg_sBOO (F : V3 × V3 × V3 → ℝ) :
    avg c.sBOO F = (∑ a : Fin 3, ∑ m1 : Fin 8, ∑ m2 : Fin 8,
      if m2 ≠ m1 then F (c.b a, c.o m1, c.o m2) else 0) / 168 := by
  unfold avg; rw [sum_sBOO, len_sBOO]; norm_num

theorem avg_sOOO (F : V3 × V3 × V3 → ℝ) :
    avg c.sOOO F = (∑ m0 : Fin 8, ∑ m1 : Fin 8, ∑ m2 : Fin 8,
      if m1 ≠ m0 ∧ m2 ≠ m0 ∧ m2 ≠ m1 then F (c.o m0, c.o m1, c.o m2) else 0) / 336 := by
  unfold avg; rw [sum_sOOO, len_sOOO]; norm_num

/-! ### Pair marginals and symmetries -/

theorem unifBB1 (f : ℝ → ℝ) : avg c.sBB (fun q => f (dot3 c.y q.1)) = avg c.sB (fun q => f (dot3 q.1 q.2)) := by
  rw [avg_sBB, avg_sB]
  have : ∀ a : Fin 3, (∑ a' : Fin 3, if a' ≠ a then f (dot3 c.y (c.b a)) else 0) = 2 * f (dot3 c.y (c.b a)) := by
    intro a; rw [← card_ne3 a, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _; split_ifs <;> simp
  simp only [this, ← Finset.mul_sum]; ring

theorem symBB (F : V3 → V3 → ℝ) : avg c.sBB (fun q => F q.1 q.2) = avg c.sBB (fun q => F q.2 q.1) := by
  rw [avg_sBB, avg_sBB]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro a' _
  by_cases h : a = a' <;> simp [h, Ne.symm]

theorem unifBB2 (f : ℝ → ℝ) : avg c.sBB (fun q => f (dot3 c.y q.2)) = avg c.sB (fun q => f (dot3 q.1 q.2)) := by
  rw [symBB c (fun u v => f (dot3 c.y v)), unifBB1]

theorem margBO1 (f : ℝ → ℝ) : avg c.sBO (fun q => f (dot3 c.y q.1)) = avg c.sB (fun q => f (dot3 q.1 q.2)) := by
  rw [avg_sBO, avg_sB]
  have : ∀ a : Fin 3, (∑ _m : Fin 8, f (dot3 c.y (c.b a))) = 8 * f (dot3 c.y (c.b a)) := by
    intro a; simp [Finset.sum_const, nsmul_eq_mul]
  simp only [this, ← Finset.mul_sum]; ring

theorem margBO2 (f : ℝ → ℝ) : avg c.sBO (fun q => f (dot3 c.y q.2)) = avg c.sO (fun q => f (dot3 q.1 q.2)) := by
  rw [avg_sBO, avg_sO, Finset.sum_comm]
  have : ∀ m : Fin 8, (∑ _a : Fin 3, f (dot3 c.y (c.o m))) = 3 * f (dot3 c.y (c.o m)) := by
    intro m; simp [Finset.sum_const, nsmul_eq_mul]
  simp only [this, ← Finset.mul_sum]; ring

theorem unifOO1 (f : ℝ → ℝ) : avg c.sOO (fun q => f (dot3 c.y q.1)) = avg c.sO (fun q => f (dot3 q.1 q.2)) := by
  rw [avg_sOO, avg_sO]
  have : ∀ m : Fin 8, (∑ m' : Fin 8, if m' ≠ m then f (dot3 c.y (c.o m)) else 0) = 7 * f (dot3 c.y (c.o m)) := by
    intro m; rw [← card_ne8 m, Finset.sum_mul]; apply Finset.sum_congr rfl; intro m' _; split_ifs <;> simp
  simp only [this, ← Finset.mul_sum]; ring

theorem symOO (F : V3 → V3 → ℝ) : avg c.sOO (fun q => F q.1 q.2) = avg c.sOO (fun q => F q.2 q.1) := by
  rw [avg_sOO, avg_sOO]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro m' _
  by_cases h : m = m' <;> simp [h, Ne.symm]

theorem unifOO2 (f : ℝ → ℝ) : avg c.sOO (fun q => f (dot3 c.y q.2)) = avg c.sO (fun q => f (dot3 q.1 q.2)) := by
  rw [symOO c (fun u v => f (dot3 c.y v)), unifOO1]

/-! ### Triple vertex-swap symmetries and single-edge marginals -/

theorem symBBB_01 (F : V3 → V3 → V3 → ℝ) :
    avg c.sBBB (fun q => F q.2.1 q.1 q.2.2) = avg c.sBBB (fun q => F q.1 q.2.1 q.2.2) := by
  rw [avg_sBBB, avg_sBBB]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  by_cases h01 : a1 = a0 <;> by_cases h02 : a2 = a0 <;> by_cases h12 : a2 = a1 <;>
    simp [h01, h02, h12, Ne.symm]

theorem symBBB_12 (F : V3 → V3 → V3 → ℝ) :
    avg c.sBBB (fun q => F q.1 q.2.2 q.2.1) = avg c.sBBB (fun q => F q.1 q.2.1 q.2.2) := by
  rw [avg_sBBB, avg_sBBB]; congr 1
  apply Finset.sum_congr rfl; intro a0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  by_cases h01 : a1 = a0 <;> by_cases h02 : a2 = a0 <;> by_cases h12 : a2 = a1 <;>
    simp [h01, h02, h12, Ne.symm]

theorem symBBO_01 (F : V3 → V3 → V3 → ℝ) :
    avg c.sBBO (fun q => F q.2.1 q.1 q.2.2) = avg c.sBBO (fun q => F q.1 q.2.1 q.2.2) := by
  rw [avg_sBBO, avg_sBBO]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
  by_cases h01 : a1 = a0 <;> simp [h01, Ne.symm]

theorem symBOO_12 (F : V3 → V3 → V3 → ℝ) :
    avg c.sBOO (fun q => F q.1 q.2.2 q.2.1) = avg c.sBOO (fun q => F q.1 q.2.1 q.2.2) := by
  rw [avg_sBOO, avg_sBOO]; congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m1 _; apply Finset.sum_congr rfl; intro m2 _
  by_cases h12 : m2 = m1 <;> simp [h12, Ne.symm]

theorem symOOO_01 (F : V3 → V3 → V3 → ℝ) :
    avg c.sOOO (fun q => F q.2.1 q.1 q.2.2) = avg c.sOOO (fun q => F q.1 q.2.1 q.2.2) := by
  rw [avg_sOOO, avg_sOOO]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m0 _; apply Finset.sum_congr rfl; intro m1 _
  apply Finset.sum_congr rfl; intro m2 _
  by_cases h01 : m1 = m0 <;> by_cases h02 : m2 = m0 <;> by_cases h12 : m2 = m1 <;>
    simp [h01, h02, h12, Ne.symm]

theorem symOOO_12 (F : V3 → V3 → V3 → ℝ) :
    avg c.sOOO (fun q => F q.1 q.2.2 q.2.1) = avg c.sOOO (fun q => F q.1 q.2.1 q.2.2) := by
  rw [avg_sOOO, avg_sOOO]; congr 1
  apply Finset.sum_congr rfl; intro m0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m1 _; apply Finset.sum_congr rfl; intro m2 _
  by_cases h01 : m1 = m0 <;> by_cases h02 : m2 = m0 <;> by_cases h12 : m2 = m1 <;>
    simp [h01, h02, h12, Ne.symm]

theorem margBBB_01 (f : V3 → V3 → ℝ) :
    avg c.sBBB (fun q => f q.1 q.2.1) = avg c.sBB (fun q => f q.1 q.2) := by
  rw [avg_sBBB, avg_sBB]; congr 1
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
  by_cases h01 : a1 ≠ a0
  · rw [if_pos h01]
    have : (∑ a2 : Fin 3, if a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 then f (c.b a0) (c.b a1) else 0) =
        1 * f (c.b a0) (c.b a1) := by
      rw [← card_ne2_3 a0 a1 h01, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a2 _
      by_cases h2 : a2 ≠ a0 ∧ a2 ≠ a1 <;> simp [h01, h2]
    rw [this, one_mul]
  · rw [if_neg h01]; apply Finset.sum_eq_zero; intro a2 _; simp [h01]

theorem margBBB_02 (f : V3 → V3 → ℝ) :
    avg c.sBBB (fun q => f q.1 q.2.2) = avg c.sBB (fun q => f q.1 q.2) := by
  rw [symBBB_12 c (fun u v _ => f u v), margBBB_01]

theorem margBBB_12 (f : V3 → V3 → ℝ) :
    avg c.sBBB (fun q => f q.2.1 q.2.2) = avg c.sBB (fun q => f q.1 q.2) := by
  rw [symBBB_01 c (fun u _ w => f u w), margBBB_02]

theorem margBBO_01 (f : V3 → V3 → ℝ) :
    avg c.sBBO (fun q => f q.1 q.2.1) = avg c.sBB (fun q => f q.1 q.2) := by
  rw [avg_sBBO, avg_sBB]
  have : ∀ a0 a1 : Fin 3,
      (if a1 ≠ a0 then ∑ _m : Fin 8, f (c.b a0) (c.b a1) else 0) =
        8 * (if a1 ≠ a0 then f (c.b a0) (c.b a1) else 0) := by
    intro a0 a1; split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
  simp only [this, ← Finset.mul_sum]; ring

theorem margBBO_02 (f : V3 → V3 → ℝ) :
    avg c.sBBO (fun q => f q.1 q.2.2) = avg c.sBO (fun q => f q.1 q.2) := by
  rw [avg_sBBO, avg_sBO]
  have : ∀ a0 : Fin 3,
      (∑ a1 : Fin 3, if a1 ≠ a0 then ∑ m : Fin 8, f (c.b a0) (c.o m) else 0) =
        2 * ∑ m : Fin 8, f (c.b a0) (c.o m) := by
    intro a0; rw [← card_ne3 a0, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a1 _; split_ifs <;> simp
  simp only [this, ← Finset.mul_sum]; ring

theorem margBBO_12 (f : V3 → V3 → ℝ) :
    avg c.sBBO (fun q => f q.2.1 q.2.2) = avg c.sBO (fun q => f q.1 q.2) := by
  rw [symBBO_01 c (fun u _ w => f u w), margBBO_02]

theorem margBOO_01 (f : V3 → V3 → ℝ) :
    avg c.sBOO (fun q => f q.1 q.2.1) = avg c.sBO (fun q => f q.1 q.2) := by
  rw [avg_sBOO, avg_sBO]
  have : ∀ (a : Fin 3) (m1 : Fin 8),
      (∑ m2 : Fin 8, if m2 ≠ m1 then f (c.b a) (c.o m1) else 0) = 7 * f (c.b a) (c.o m1) := by
    intro a m1; rw [← card_ne8 m1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m2 _; split_ifs <;> simp
  simp only [this, ← Finset.mul_sum]; ring

theorem margBOO_02 (f : V3 → V3 → ℝ) :
    avg c.sBOO (fun q => f q.1 q.2.2) = avg c.sBO (fun q => f q.1 q.2) := by
  rw [symBOO_12 c (fun u v _ => f u v), margBOO_01]

theorem margBOO_12 (f : V3 → V3 → ℝ) :
    avg c.sBOO (fun q => f q.2.1 q.2.2) = avg c.sOO (fun q => f q.1 q.2) := by
  rw [avg_sBOO, avg_sOO]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem margOOO_01 (f : V3 → V3 → ℝ) :
    avg c.sOOO (fun q => f q.1 q.2.1) = avg c.sOO (fun q => f q.1 q.2) := by
  rw [avg_sOOO, avg_sOO]
  have : ∀ m0 m1 : Fin 8,
      (∑ m2 : Fin 8, if m1 ≠ m0 ∧ m2 ≠ m0 ∧ m2 ≠ m1 then f (c.o m0) (c.o m1) else 0) =
        6 * (if m1 ≠ m0 then f (c.o m0) (c.o m1) else 0) := by
    intro m0 m1
    by_cases h01 : m1 ≠ m0
    · rw [if_pos h01, ← card_ne2_8 m0 m1 h01, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m2 _
      by_cases h2 : m2 ≠ m0 ∧ m2 ≠ m1 <;> simp [h01, h2]
    · rw [if_neg h01, mul_zero]; apply Finset.sum_eq_zero; intro m2 _; simp [h01]
  simp only [this, ← Finset.mul_sum]; ring

theorem margOOO_02 (f : V3 → V3 → ℝ) :
    avg c.sOOO (fun q => f q.1 q.2.2) = avg c.sOO (fun q => f q.1 q.2) := by
  rw [symOOO_12 c (fun u v _ => f u v), margOOO_01]

theorem margOOO_12 (f : V3 → V3 → ℝ) :
    avg c.sOOO (fun q => f q.2.1 q.2.2) = avg c.sOO (fun q => f q.1 q.2) := by
  rw [symOOO_01 c (fun u _ w => f u w), margOOO_02]

end Cfg3

/-! ## `Scheme3`: moment rows, canonical triple keys, moment vector `yv`, and `momsem3` -/

def paL3 : List ℕ := [0, 0, 0, 0, 1]
def pbL3 : List ℕ := [0, 0, 0, 1, 1]

def sort2 (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

def sort3 (a b c : ℕ) : K3 :=
  let p1 := sort2 a b
  let p2 := sort2 p1.2 c
  let p3 := sort2 p1.1 p2.1
  (p3.1, p3.2, p2.2)

theorem sort2_sum (a b : ℕ) : (sort2 a b).1 + (sort2 a b).2 = a + b := by
  unfold sort2; split_ifs <;> omega

theorem sort3_sum (a b c : ℕ) : (sort3 a b c).1 + (sort3 a b c).2.1 + (sort3 a b c).2.2 = a + b + c := by
  unfold sort3
  dsimp only
  have h1 := sort2_sum a b
  have h2 := sort2_sum (sort2 a b).2 c
  have h3 := sort2_sum (sort2 a b).1 (sort2 (sort2 a b).2 c).1
  omega

def canonTr (tg : ℕ) (k : K3) : K3 :=
  if tg = 1 then (k.1, (sort2 k.2.1 k.2.2).1, (sort2 k.2.1 k.2.2).2)
  else if tg = 2 then ((sort2 k.1 k.2.1).1, (sort2 k.1 k.2.1).2, k.2.2)
  else sort3 k.1 k.2.1 k.2.2

theorem canonTr_sum (tg : ℕ) (k : K3) :
    (canonTr tg k).1 + (canonTr tg k).2.1 + (canonTr tg k).2.2 = k.1 + k.2.1 + k.2.2 := by
  unfold canonTr
  split_ifs
  · dsimp only; have := sort2_sum k.2.1 k.2.2; omega
  · dsimp only; have := sort2_sum k.1 k.2.1; omega
  · exact sort3_sum k.1 k.2.1 k.2.2

/-- Edge chord type (`2: BB, 3: BO, 4: OO`) of slot `0=(0,1), 1=(0,2), 2=(1,2)` for triple type `tg=0..3`. -/
def edgeG (tg slot : ℕ) : ℕ :=
  if tg = 0 then 2
  else if tg = 1 then (if slot = 0 then 2 else 3)
  else if tg = 2 then (if slot = 2 then 4 else 3)
  else 4

theorem edgeG_lt5 (tg slot : ℕ) : edgeG tg slot < 5 := by
  unfold edgeG; repeat (first | split_ifs | omega)

def TBLK (nt : ℕ) : ℕ := (2 * nt + 1) ^ 3

def colTr (sc : Scheme) (nt tg : ℕ) (k : K3) : ℕ :=
  let D := 2 * nt + 1
  1 + 5 * sc.BLK + tg * TBLK nt + (k.1 * D * D + k.2.1 * D + k.2.2)

def mom3 (sc : Scheme) (nt st : ℕ) (k : K3) : Row :=
  if st < 10 then
    if st = 2 && decide (0 < k.2.1) then
      nrmR (rlin [(1 / 2, sc.mom 2 (k.1 + k.2.1, 0, k.2.2)),
                  (1 / 2, sc.mom 2 (Thomson.Sem.dist k.1 k.2.1, 0, k.2.2))])
    else sc.mom st k
  else
    let tg := st - 10
    if k.1 + k.2.1 + k.2.2 = 0 then [(0, 1)]
    else if k.2.1 + k.2.2 = 0 then sc.unimomRow (edgeG tg 0) k.1
    else if k.1 + k.2.2 = 0 then sc.unimomRow (edgeG tg 1) k.2.1
    else if k.1 + k.2.1 = 0 then sc.unimomRow (edgeG tg 2) k.2.2
    else [(colTr sc nt tg (canonTr tg k), 1)]

def supp3 (sc : Scheme) (nt st : ℕ) (k : K3) : Bool :=
  if 14 ≤ st then false
  else if st < 10 then
    if st = 2 && decide (0 < k.2.1) then
      decide (k.1 + k.2.1 + k.2.2 ≤ 2 * sc.h)
    else sc.supp st k
  else
    if k.1 + k.2.1 + k.2.2 = 0 then true
    else if k.2.1 + k.2.2 = 0 then decide (k.1 ≤ sc.maxd)
    else if k.1 + k.2.2 = 0 then decide (k.2.1 ≤ sc.maxd)
    else if k.1 + k.2.1 = 0 then decide (k.2.2 ≤ sc.maxd)
    else decide (0 < nt ∧ k.1 + k.2.1 + k.2.2 ≤ 2 * nt)

noncomputable def crdG3 (sc : Scheme) (c : Cfg3) (g : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if g < 2 then (nx sc g (dot3 q.1 q.2), 0, 0)
  else (nx sc (paL3.getD g 0) (dot3 c.y q.1), nx sc (pbL3.getD g 0) (dot3 c.y q.2), nx sc g (dot3 q.1 q.2))

noncomputable def crdTr (sc : Scheme) (q : V3 × V3 × V3) : ℝ × ℝ × ℝ :=
  (nx sc 2 (dot3 q.1 q.2.1), nx sc 2 (dot3 q.1 q.2.2), nx sc 2 (dot3 q.2.1 q.2.2))

noncomputable def Sx3 (c : Cfg3) (st : ℕ) : List (V3 × V3 × V3) :=
  if st < 10 then (c.samp (if st < 5 then st else st - 5)).map (fun q => (q.1, q.2, c.y))
  else c.tsamp (st - 10)

noncomputable def Ox3 (st : ℕ) (q : V3 × V3 × V3) : ℝ :=
  if st < 5 then 1 else if st < 10 then 1 / chd q.1 q.2.1 else 1

noncomputable def Cx3 (sc : Scheme) (c : Cfg3) (st : ℕ) (q : V3 × V3 × V3) : ℝ × ℝ × ℝ :=
  if st < 5 then crdG3 sc c st (q.1, q.2.1)
  else if st < 10 then (sh sc (st - 5) q.1 q.2.1, 0, 0)
  else crdTr sc q

noncomputable def yv3 (sc : Scheme) (nt : ℕ) (c : Cfg3) (j : ℕ) : ℝ :=
  if j < 5 * sc.BLK then
    let g := j / sc.BLK
    let r := j % sc.BLK
    if r ≤ sc.A then
      if r = 1 then 0
      else avg (c.samp g) (fun q => cheb r (sh sc g q.1 q.2) / chd q.1 q.2)
    else
      avg (c.samp g) (fun q => m3 (Thomson.StarInst7.dec sc.D (r - (sc.A + 1)))
        (crdG3 sc c g q).1 (crdG3 sc c g q).2.1 (crdG3 sc c g q).2.2)
  else if j < 5 * sc.BLK + 4 * TBLK nt then
    let off := j - 5 * sc.BLK
    let tg := off / TBLK nt
    let r := off % TBLK nt
    avg (c.tsamp tg) (fun q => m3 (Thomson.StarInst7.dec (2 * nt + 1) r)
      (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2)
  else 0

structure SC3 (sc : Scheme) : Prop where
  ng : sc.ng = 5
  isG : sc.isG = [true, true, false, false, false]
  pa : sc.pa = paL3
  pb : sc.pb = pbL3
  sy : sc.sy = [false, false, false, false, true]
  D : sc.D = 2 * sc.h + 1
  hm : 2 * sc.h ≤ sc.maxd
  mA : sc.maxd ≤ sc.A
  cst3 : sc.cst 3 = sc.cst 2
  cst4 : sc.cst 4 = sc.cst 2
  pos : ∀ g < 5, (sc.cst g).2.1 ≠ 0 ∧ (sc.cst g).2.2.2 ≠ 0
  keys : ∀ g < 5, ∀ t ≤ sc.maxd, (nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)]
    (sc.tpair g t).1)).all (fun e => decide (e.1 ≤ sc.A)) = true

def Good3 (c : Cfg3) : Prop :=
  (∀ g < 5, ∀ q ∈ c.samp g, dot3 q.1 q.2 < 1) ∧
  (∀ a a' : Fin 3, dot3 c.y (c.b a) = dot3 c.y (c.b a'))

theorem avg_map {α β : Type*} (L : List α) (f : α → β) (g : β → ℝ) :
    avg (L.map f) g = avg L (fun x => g (f x)) := by
  unfold avg; rw [List.map_map, List.length_map]; rfl

theorem nx_edgeG (sc : Scheme) (h : SC3 sc) (tg slot : ℕ) (t : ℝ) :
    nx sc (edgeG tg slot) t = nx sc 2 t := by
  unfold edgeG nx
  split_ifs <;> simp [h.cst3, h.cst4]

theorem ext_colT3 (sc : Scheme) (nt : ℕ) (c : Cfg3) (g a : ℕ) (hg : g < 5) (ha : a ≤ sc.A) :
    ext (yv3 sc nt c) (sc.colT g a) =
      if a = 1 then 0 else avg (c.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have haB : a < sc.BLK := by unfold Scheme.BLK; omega
  have hlt : a + g * sc.BLK < 5 * sc.BLK := by nlinarith
  have e : sc.colT g a = (a + g * sc.BLK) + 1 := by unfold Scheme.colT; ring
  rw [e]
  show yv3 sc nt c (a + g * sc.BLK) = _
  have h1 : (a + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt haB, zero_add]
  have h2 : (a + g * sc.BLK) % sc.BLK = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haB]
  unfold yv3
  rw [if_pos hlt, h1, h2, if_pos ha]

theorem ext_colM3 (sc : Scheme) (nt : ℕ) (c : Cfg3) (g : ℕ) (k : K3) (hg : g < 5)
    (h1 : k.1 < sc.D) (h2 : k.2.1 < sc.D) (h3 : k.2.2 < sc.D) :
    ext (yv3 sc nt c) (sc.colM g k) =
      avg (c.samp g) (fun q => m3 k (crdG3 sc c g q).1 (crdG3 sc c g q).2.1 (crdG3 sc c g q).2.2) := by
  set idx := k.1 * sc.D * sc.D + k.2.1 * sc.D + k.2.2 with hidx
  have hidxlt : idx < sc.D ^ 3 := by
    have : k.2.1 * sc.D + k.2.2 < sc.D * sc.D := by nlinarith
    have : idx < (k.1 + 1) * (sc.D * sc.D) := by rw [hidx]; nlinarith
    calc idx < (k.1 + 1) * (sc.D * sc.D) := this
      _ ≤ sc.D * (sc.D * sc.D) := Nat.mul_le_mul_right _ (by omega)
      _ = sc.D ^ 3 := by ring
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have hrB : sc.A + 1 + idx < sc.BLK := by unfold Scheme.BLK; omega
  have hlt : (sc.A + 1 + idx) + g * sc.BLK < 5 * sc.BLK := by nlinarith
  have e : sc.colM g k = ((sc.A + 1 + idx) + g * sc.BLK) + 1 := by unfold Scheme.colM; rw [hidx]; ring
  rw [e]
  show yv3 sc nt c ((sc.A + 1 + idx) + g * sc.BLK) = _
  have e1 : ((sc.A + 1 + idx) + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
  have e2 : ((sc.A + 1 + idx) + g * sc.BLK) % sc.BLK = sc.A + 1 + idx := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrB]
  unfold yv3
  rw [if_pos hlt, e1, e2, if_neg (by omega), show sc.A + 1 + idx - (sc.A + 1) = idx by omega, hidx,
    Thomson.StarInst7.dec_enc sc.D k.1 k.2.1 k.2.2 h1 h2 h3]

theorem ext_colTr3 (sc : Scheme) (nt : ℕ) (c : Cfg3) (tg : ℕ) (k : K3) (htg : tg < 4)
    (h1 : k.1 < 2 * nt + 1) (h2 : k.2.1 < 2 * nt + 1) (h3 : k.2.2 < 2 * nt + 1) :
    ext (yv3 sc nt c) (colTr sc nt tg k) =
      avg (c.tsamp tg) (fun q => m3 k (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) := by
  set D := 2 * nt + 1 with hDdef
  set idx := k.1 * D * D + k.2.1 * D + k.2.2 with hidx
  have hTB : TBLK nt = D ^ 3 := rfl
  have hidxlt : idx < TBLK nt := by
    rw [hTB]
    have : k.2.1 * D + k.2.2 < D * D := by nlinarith
    have : idx < (k.1 + 1) * (D * D) := by rw [hidx]; nlinarith
    calc idx < (k.1 + 1) * (D * D) := this
      _ ≤ D * (D * D) := Nat.mul_le_mul_right _ (by omega)
      _ = D ^ 3 := by ring
  have hTB0 : 0 < TBLK nt := by omega
  set j := 5 * sc.BLK + (idx + tg * TBLK nt) with hjdef
  have e : colTr sc nt tg k = j + 1 := by
    unfold colTr; dsimp only; rw [← hDdef, ← hidx, hjdef]; ring
  rw [e]
  show yv3 sc nt c j = _
  have hge : ¬ j < 5 * sc.BLK := by omega
  have hlt : j < 5 * sc.BLK + 4 * TBLK nt := by nlinarith
  have hoff : j - 5 * sc.BLK = idx + tg * TBLK nt := by omega
  have e1 : (idx + tg * TBLK nt) / TBLK nt = tg := by
    rw [Nat.add_mul_div_right _ _ hTB0, Nat.div_eq_of_lt hidxlt, zero_add]
  have e2 : (idx + tg * TBLK nt) % TBLK nt = idx := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidxlt]
  unfold yv3
  rw [if_neg hge, if_pos hlt]
  dsimp only
  rw [hoff, e1, e2, ← hDdef, hidx, Thomson.StarInst7.dec_enc D k.1 k.2.1 k.2.2 h1 h2 h3]

theorem chordRow_val3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) (hs : Good3 c) (g a : ℕ)
    (hg : g < 5) (ha : a ≤ sc.A) :
    rval (sc.chordRow g a) (ext (yv3 sc nt c)) =
      avg (c.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  unfold Scheme.chordRow
  split_ifs with h1
  · subst h1
    rw [rval_nrmR]
    simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT3 sc nt c g 0 hg (by omega), if_neg (by norm_num)]
    have hw := (h.pos g hg).2
    have hw' : ((sc.cst g).2.2.2 : ℝ) ≠ 0 := by exact_mod_cast hw
    rw [show ext (yv3 sc nt c) 0 = 1 from rfl]
    have hpt : ∀ q ∈ c.samp g, cheb 1 (sh sc g q.1 q.2) / chd q.1 q.2 =
        1 / (sc.cst g).2.2.2 + (-(sc.cst g).2.2.1 / (sc.cst g).2.2.2) * (cheb 0 (sh sc g q.1 q.2) / chd q.1 q.2) := by
      intro q hq
      have hd := (chd_pos q.1 q.2 (hs.1 g hg q hq)).ne'
      rw [cheb_one, cheb_zero, sh]; field_simp; ring
    rw [avg_congr _ _ _ hpt, avg_add, avg_mul, Thomson.StarInst7.avg_const _ (c.samp_ne_nil g)]
    push_cast; ring
  · simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT3 sc nt c g a hg ha, if_neg h1]; push_cast; ring

theorem group_val3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) (hs : Good3 c) (g t : ℕ)
    (hg : g < 5) (ht : t ≤ sc.maxd) :
    rval (sc.unimomRow g t) (ext (yv3 sc nt c)) =
      avg (c.samp g) (fun q => cheb t (nx sc g (dot3 q.1 q.2))) := by
  by_cases h0 : t = 0
  · subst h0
    simp only [Scheme.unimomRow, if_true, rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show ext (yv3 sc nt c) 0 = 1 from rfl]
    simp only [cheb_zero]
    rw [Thomson.StarInst7.avg_const _ (c.samp_ne_nil g)]; push_cast; ring
  · exact unimom_val sc g t h0 _ (c.samp g) (h.pos g hg).1 (h.pos g hg).2
      (fun a ha => chordRow_val3 sc h nt c hs g a hg ha) (h.keys g hg t ht) (hs.1 g hg)

/-- Value of `sc.mom` for `st < 10` when `st ≠ 2 ∨ k.2.1 = 0`. -/
theorem base_mom_val3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) (hs : Good3 c)
    (st : ℕ) (k : K3) (hst10 : st < 10) (hk : sc.supp st k = true) :
    rval (sc.mom st k) (ext (yv3 sc nt c)) =
      avg (Sx3 c st) (fun q => Ox3 st q * m3 k (Cx3 sc c st q).1 (Cx3 sc c st q).2.1 (Cx3 sc c st q).2.2) := by
  obtain ⟨k1, k2, k3⟩ := k
  unfold Scheme.supp at hk
  unfold Scheme.mom
  rw [h.ng] at hk ⊢
  rw [if_neg (show ¬ 2 * 5 ≤ st by omega)] at hk
  by_cases h5 : 5 ≤ st
  · rw [if_pos h5] at hk ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
    subst hk2; subst hk3
    have hg : st - 5 < 5 := by omega
    rw [chordRow_val3 sc h nt c hs (st - 5) k1 hg hk1]
    simp only [Sx3, Ox3, Cx3, if_pos hst10, if_neg (show ¬ st < 5 by omega)]
    rw [avg_map]
    apply avg_congr; intro q _
    simp only [m3, cheb_zero]; ring
  · rw [if_neg h5] at hk ⊢
    have hst : st < 5 := by omega
    simp only [Sx3, Ox3, Cx3, if_pos hst10, if_pos hst]
    rw [avg_map]
    by_cases hG : st < 2
    · have hig : sc.isG.getD st false = true := by rw [h.isG]; interval_cases st <;> rfl
      rw [if_pos hig] at hk ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
      subst hk2; subst hk3
      rw [group_val3 sc h nt c hs st k1 hst hk1]
      apply avg_congr; intro q _
      simp only [crdG3, if_pos hG, m3, cheb_zero]; ring
    · have hig : sc.isG.getD st false = false := by rw [h.isG]; interval_cases st <;> rfl
      rw [if_neg (by rw [hig]; decide)] at hk ⊢
      have hcr : ∀ q : V3 × V3, crdG3 sc c st q =
          (nx sc (paL3.getD st 0) (dot3 c.y q.1), nx sc (pbL3.getD st 0) (dot3 c.y q.2), nx sc st (dot3 q.1 q.2)) := by
        intro q; simp only [crdG3, if_neg hG]
      simp only [hcr]
      by_cases c1 : k1 + k2 = 0
      · rw [if_pos c1] at hk ⊢
        obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k2 = 0 := by omega
        rw [group_val3 sc h nt c hs st k3 hst (by simpa using hk)]
        apply avg_congr; intro q _
        simp only [m3, cheb_zero]; ring
      · rw [if_neg c1] at hk ⊢
        by_cases c2 : k2 + k3 = 0
        · rw [if_pos c2] at hk ⊢
          obtain ⟨rfl, rfl⟩ : k2 = 0 ∧ k3 = 0 := by omega
          rw [h.pa]
          have hm1 : avg (c.samp st) (fun q => cheb k1 (nx sc (paL3.getD st 0) (dot3 c.y q.1))) =
              avg (c.samp (paL3.getD st 0)) (fun q => cheb k1 (nx sc (paL3.getD st 0) (dot3 q.1 q.2))) := by
            interval_cases st
            · exact c.unifBB1 (fun t => cheb k1 (nx sc 0 t))
            · exact c.margBO1 (fun t => cheb k1 (nx sc 0 t))
            · exact c.unifOO1 (fun t => cheb k1 (nx sc 1 t))
          have hpa : paL3.getD st 0 < 5 := by interval_cases st <;> decide
          rw [group_val3 sc h nt c hs _ k1 hpa (by simpa using hk), ← hm1]
          apply avg_congr; intro q _
          simp only [m3, cheb_zero]; ring
        · rw [if_neg c2] at hk ⊢
          by_cases c3 : k1 + k3 = 0
          · rw [if_pos c3] at hk ⊢
            obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k3 = 0 := by omega
            rw [h.pb]
            have hm2 : avg (c.samp st) (fun q => cheb k2 (nx sc (pbL3.getD st 0) (dot3 c.y q.2))) =
                avg (c.samp (pbL3.getD st 0)) (fun q => cheb k2 (nx sc (pbL3.getD st 0) (dot3 q.1 q.2))) := by
              interval_cases st
              · exact c.unifBB2 (fun t => cheb k2 (nx sc 0 t))
              · exact c.margBO2 (fun t => cheb k2 (nx sc 1 t))
              · exact c.unifOO2 (fun t => cheb k2 (nx sc 1 t))
            have hpb : pbL3.getD st 0 < 5 := by interval_cases st <;> decide
            rw [group_val3 sc h nt c hs _ k2 hpb (by simpa using hk), ← hm2]
            apply avg_congr; intro q _
            simp only [m3, cheb_zero]; ring
          · rw [if_neg c3] at hk ⊢
            have hdeg : k1 + k2 + k3 ≤ 2 * sc.h := by simpa using hk
            have hD := h.D
            interval_cases st
            · -- st = 2 (BB)
              have hsy : sc.sy.getD 2 false = false := by rw [h.sy]; rfl
              simp only [hsy, Bool.false_and, Bool.false_eq_true, if_false]
              simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              push_cast; rw [one_mul, ext_colM3 sc nt c 2 _ (by norm_num) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
              simp only [hcr]
              apply avg_congr; intro q _; ring
            · -- st = 3 (BO)
              have hsy : sc.sy.getD 3 false = false := by rw [h.sy]; rfl
              simp only [hsy, Bool.false_and, Bool.false_eq_true, if_false]
              simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              push_cast; rw [one_mul, ext_colM3 sc nt c 3 _ (by norm_num) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
              simp only [hcr]
              apply avg_congr; intro q _; ring
            · -- st = 4 (OO, symmetric)
              have hsy : sc.sy.getD 4 false = true := by rw [h.sy]; rfl
              simp only [hsy, Bool.true_and]
              simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              push_cast; rw [one_mul]
              split_ifs with hsw
              · rw [ext_colM3 sc nt c 4 _ (by norm_num) (by simp; omega) (by simp; omega) (by simp; omega)]
                simp only [hcr, show c.samp 4 = c.sOO from rfl,
                  show paL3.getD 4 0 = 1 from rfl, show pbL3.getD 4 0 = 1 from rfl]
                rw [c.symOO (fun u v => m3 (k2, k1, k3) (nx sc 1 (dot3 c.y u)) (nx sc 1 (dot3 c.y v)) (nx sc 4 (dot3 u v)))]
                apply avg_congr; intro q _
                rw [Thomson.StarInst7.dot3_comm q.2 q.1, one_mul]
                exact Thomson.StarInst7.m3_swap (k1, k2, k3) _ _ _
              · rw [ext_colM3 sc nt c 4 _ (by norm_num) (by simp; omega) (by simp; omega) (by simp; omega)]
                simp only [hcr]
                apply avg_congr; intro q _; ring

theorem avg_sort2_yz (sc : Scheme) (S : List (V3 × V3 × V3))
    (hsym : ∀ F : V3 → V3 → V3 → ℝ, avg S (fun q => F q.2.1 q.1 q.2.2) = avg S (fun q => F q.1 q.2.1 q.2.2))
    (a b d : ℕ) :
    avg S (fun q => m3 (a, (sort2 b d).1, (sort2 b d).2)
      (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
    avg S (fun q => m3 (a, b, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) := by
  unfold sort2
  split_ifs with hle
  · rfl
  · dsimp only [crdTr]
    rw [← hsym (fun u v w => m3 (a, b, d) (nx sc 2 (dot3 u v)) (nx sc 2 (dot3 u w)) (nx sc 2 (dot3 v w)))]
    apply avg_congr; intro q _
    simp only [m3, Thomson.StarInst7.dot3_comm q.2.1 q.1]
    ring

theorem avg_sort2_xy (sc : Scheme) (S : List (V3 × V3 × V3))
    (hsym : ∀ F : V3 → V3 → V3 → ℝ, avg S (fun q => F q.1 q.2.2 q.2.1) = avg S (fun q => F q.1 q.2.1 q.2.2))
    (a b d : ℕ) :
    avg S (fun q => m3 ((sort2 a b).1, (sort2 a b).2, d)
      (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
    avg S (fun q => m3 (a, b, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) := by
  unfold sort2
  split_ifs with hle
  · rfl
  · dsimp only [crdTr]
    rw [← hsym (fun u v w => m3 (a, b, d) (nx sc 2 (dot3 u v)) (nx sc 2 (dot3 u w)) (nx sc 2 (dot3 v w)))]
    apply avg_congr; intro q _
    simp only [m3, Thomson.StarInst7.dot3_comm q.2.2 q.2.1]
    ring

theorem avg_canonTr (sc : Scheme) (c : Cfg3) (tg : ℕ) (htg : tg < 4) (k : K3) :
    avg (c.tsamp tg) (fun q => m3 (canonTr tg k) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
      avg (c.tsamp tg) (fun q => m3 k (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) := by
  obtain ⟨a, b, d⟩ := k
  interval_cases tg
  · change avg c.sBBB (fun q => m3 (sort3 a b d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
      avg c.sBBB (fun q => m3 (a, b, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2)
    unfold sort3; dsimp only
    rw [avg_sort2_xy sc c.sBBB c.symBBB_12, avg_sort2_yz sc c.sBBB c.symBBB_01, avg_sort2_xy sc c.sBBB c.symBBB_12]
  · change avg c.sBBO (fun q => m3 (a, (sort2 b d).1, (sort2 b d).2) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
      avg c.sBBO (fun q => m3 (a, b, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2)
    exact avg_sort2_yz sc c.sBBO c.symBBO_01 a b d
  · change avg c.sBOO (fun q => m3 ((sort2 a b).1, (sort2 a b).2, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
      avg c.sBOO (fun q => m3 (a, b, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2)
    exact avg_sort2_xy sc c.sBOO c.symBOO_12 a b d
  · change avg c.sOOO (fun q => m3 (sort3 a b d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2) =
      avg c.sOOO (fun q => m3 (a, b, d) (crdTr sc q).1 (crdTr sc q).2.1 (crdTr sc q).2.2)
    unfold sort3; dsimp only
    rw [avg_sort2_xy sc c.sOOO c.symOOO_12, avg_sort2_yz sc c.sOOO c.symOOO_01, avg_sort2_xy sc c.sOOO c.symOOO_12]

theorem mem_sBB {c : Cfg3} {q : V3 × V3} (h : q ∈ c.sBB) : ∃ a a', a' ≠ a ∧ q = (c.b a, c.b a') := by
  simp only [Cfg3.sBB, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p.1, p.2, mem_pairsNe hp, rfl⟩

theorem supp_bb_zero (sc : Scheme) (h : SC3 sc) (a c0 : ℕ) (hdeg : a + c0 ≤ 2 * sc.h) :
    sc.supp 2 (a, 0, c0) = true := by
  have hm := h.hm
  unfold Scheme.supp
  rw [h.ng, if_neg (by norm_num), if_neg (by norm_num)]
  have hig : sc.isG.getD 2 false = false := by rw [h.isG]; rfl
  rw [if_neg (by rw [hig]; decide)]
  dsimp only
  split_ifs <;> simp <;> omega

theorem momsem3 (sc : Scheme) (h : SC3 sc) (nt : ℕ) (c : Cfg3) (hs : Good3 c) :
    MomSem (Sx3 c) Ox3 (Cx3 sc c) (mom3 sc nt) (supp3 sc nt) (ext (yv3 sc nt c)) := by
  intro st k hk
  obtain ⟨k1, k2, k3⟩ := k
  unfold supp3 at hk
  by_cases h14 : 14 ≤ st
  · simp [h14] at hk
  rw [if_neg h14] at hk
  unfold mom3
  by_cases h10 : st < 10
  · rw [if_pos h10] at hk ⊢
    by_cases hbb : (st = 2 && decide (0 < k2)) = true
    · rw [if_pos hbb] at hk ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb hk
      obtain ⟨rfl, hk2pos⟩ := hbb
      have hsum_d : Thomson.Sem.dist k1 k2 + k3 ≤ 2 * sc.h := by unfold Thomson.Sem.dist; split_ifs <;> omega
      have hs1 := supp_bb_zero sc h (k1 + k2) k3 hk
      have hs2 := supp_bb_zero sc h (Thomson.Sem.dist k1 k2) k3 hsum_d
      rw [rval_nrmR, rval_rlin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [base_mom_val3 sc h nt c hs 2 (k1 + k2, 0, k3) (by norm_num) hs1,
          base_mom_val3 sc h nt c hs 2 (Thomson.Sem.dist k1 k2, 0, k3) (by norm_num) hs2]
      simp only [Sx3, Ox3, Cx3, if_pos (show (2 : ℕ) < 10 by norm_num), if_pos (show (2 : ℕ) < 5 by norm_num),
        avg_map, show c.samp 2 = c.sBB from rfl]
      rw [← avg_mul, ← avg_mul, ← avg_add]
      apply avg_congr; intro q hq
      obtain ⟨a1, a2, _, rfl⟩ := mem_sBB hq
      simp only [crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num), show paL3.getD 2 0 = 0 from rfl,
        show pbL3.getD 2 0 = 0 from rfl, hs.2 a2 a1]
      have hcp := cheb_prod (nx sc 0 (dot3 c.y (c.b a1))) k1 k2
      simp only [m3, cheb_zero]
      push_cast; linear_combination (cheb k3 (nx sc 2 (dot3 (c.b a1) (c.b a2)))) * (-hcp)
    · rw [if_neg hbb] at hk ⊢
      exact base_mom_val3 sc h nt c hs st (k1, k2, k3) h10 hk
  · rw [if_neg h10] at hk ⊢
    have htg : st - 10 < 4 := by omega
    simp only [Sx3, Ox3, Cx3, if_neg h10, if_neg (show ¬ st < 5 by omega)]
    dsimp only at hk ⊢
    by_cases cz : k1 + k2 + k3 = 0
    · rw [if_pos cz]
      obtain ⟨rfl, rfl, rfl⟩ : k1 = 0 ∧ k2 = 0 ∧ k3 = 0 := by omega
      simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        show ext (yv3 sc nt c) 0 = 1 from rfl, m3, cheb_zero, mul_one]
      rw [Thomson.StarInst7.avg_const _ (c.tsamp_ne_nil _)]; push_cast; ring
    · rw [if_neg cz] at hk ⊢
      by_cases ce0 : k2 + k3 = 0
      · rw [if_pos ce0] at hk ⊢
        obtain ⟨rfl, rfl⟩ : k2 = 0 ∧ k3 = 0 := by omega
        rw [group_val3 sc h nt c hs (edgeG (st - 10) 0) k1 (edgeG_lt5 _ _) (by simpa using hk)]
        simp_rw [nx_edgeG sc h (st - 10) 0]
        have hm : avg (c.tsamp (st - 10)) (fun q => cheb k1 (nx sc 2 (dot3 q.1 q.2.1))) =
            avg (c.samp (edgeG (st - 10) 0)) (fun q => cheb k1 (nx sc 2 (dot3 q.1 q.2))) := by
          set tg := st - 10
          interval_cases tg <;> dsimp only [Cfg3.tsamp, Cfg3.samp, edgeG]
          · exact c.margBBB_01 (fun u v => cheb k1 (nx sc 2 (dot3 u v)))
          · exact c.margBBO_01 (fun u v => cheb k1 (nx sc 2 (dot3 u v)))
          · exact c.margBOO_01 (fun u v => cheb k1 (nx sc 2 (dot3 u v)))
          · exact c.margOOO_01 (fun u v => cheb k1 (nx sc 2 (dot3 u v)))
        rw [← hm]
        apply avg_congr; intro q _; simp only [crdTr, m3, cheb_zero]; ring
      · rw [if_neg ce0] at hk ⊢
        by_cases ce1 : k1 + k3 = 0
        · rw [if_pos ce1] at hk ⊢
          obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k3 = 0 := by omega
          rw [group_val3 sc h nt c hs (edgeG (st - 10) 1) k2 (edgeG_lt5 _ _) (by simpa using hk)]
          simp_rw [nx_edgeG sc h (st - 10) 1]
          have hm : avg (c.tsamp (st - 10)) (fun q => cheb k2 (nx sc 2 (dot3 q.1 q.2.2))) =
              avg (c.samp (edgeG (st - 10) 1)) (fun q => cheb k2 (nx sc 2 (dot3 q.1 q.2))) := by
            set tg := st - 10
            interval_cases tg <;> dsimp only [Cfg3.tsamp, Cfg3.samp, edgeG]
            · exact c.margBBB_02 (fun u v => cheb k2 (nx sc 2 (dot3 u v)))
            · exact c.margBBO_02 (fun u v => cheb k2 (nx sc 2 (dot3 u v)))
            · exact c.margBOO_02 (fun u v => cheb k2 (nx sc 2 (dot3 u v)))
            · exact c.margOOO_02 (fun u v => cheb k2 (nx sc 2 (dot3 u v)))
          rw [← hm]
          apply avg_congr; intro q _; simp only [crdTr, m3, cheb_zero]; ring
        · rw [if_neg ce1] at hk ⊢
          by_cases ce2 : k1 + k2 = 0
          · rw [if_pos ce2] at hk ⊢
            obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k2 = 0 := by omega
            rw [group_val3 sc h nt c hs (edgeG (st - 10) 2) k3 (edgeG_lt5 _ _) (by simpa using hk)]
            simp_rw [nx_edgeG sc h (st - 10) 2]
            have hm : avg (c.tsamp (st - 10)) (fun q => cheb k3 (nx sc 2 (dot3 q.2.1 q.2.2))) =
                avg (c.samp (edgeG (st - 10) 2)) (fun q => cheb k3 (nx sc 2 (dot3 q.1 q.2))) := by
              set tg := st - 10
              interval_cases tg <;> dsimp only [Cfg3.tsamp, Cfg3.samp, edgeG]
              · exact c.margBBB_12 (fun u v => cheb k3 (nx sc 2 (dot3 u v)))
              · exact c.margBBO_12 (fun u v => cheb k3 (nx sc 2 (dot3 u v)))
              · exact c.margBOO_12 (fun u v => cheb k3 (nx sc 2 (dot3 u v)))
              · exact c.margOOO_12 (fun u v => cheb k3 (nx sc 2 (dot3 u v)))
            rw [← hm]
            apply avg_congr; intro q _; simp only [crdTr, m3, cheb_zero]; ring
          · rw [if_neg ce2] at hk ⊢
            simp only [decide_eq_true_eq] at hk
            set ck := canonTr (st - 10) (k1, k2, k3) with hck
            have hcsum : ck.1 + ck.2.1 + ck.2.2 = k1 + k2 + k3 := canonTr_sum (st - 10) (k1, k2, k3)
            simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            push_cast; rw [one_mul,
              ext_colTr3 sc nt c (st - 10) ck htg (by omega) (by omega) (by omega),
              hck, avg_canonTr sc c (st - 10) htg (k1, k2, k3)]
            apply avg_congr; intro q _; ring

/-! ## Geometric hypotheses `Hyp3`, box bounds `box3`, and energy objective `energy3` -/

structure Hyp3 (sc : Scheme) (c : Cfg3) (s : ℝ) : Prop where
  unitY : dot3 c.y c.y = 1
  unitB : ∀ a, dot3 (c.b a) (c.b a) = 1
  unitO : ∀ m, dot3 (c.o m) (c.o m) = 1
  hsB : ∀ a, dot3 c.y (c.b a) = s
  hout : ∀ m, dot3 c.y (c.o m) ≤ s
  hB : ∀ a, |nx sc 0 (dot3 c.y (c.b a))| ≤ 1
  hO : ∀ m, |nx sc 1 (dot3 c.y (c.o m))| ≤ 1
  hBB : ∀ a a', a' ≠ a → |nx sc 2 (dot3 (c.b a) (c.b a'))| ≤ 1
  hBO : ∀ a m, |nx sc 3 (dot3 (c.b a) (c.o m))| ≤ 1
  hOO : ∀ m m', m' ≠ m → |nx sc 4 (dot3 (c.o m) (c.o m'))| ≤ 1
  shB : ∀ a, |sh sc 0 c.y (c.b a)| ≤ 1
  shO : ∀ m, |sh sc 1 c.y (c.o m)| ≤ 1
  shBB : ∀ a a', a' ≠ a → |sh sc 2 (c.b a) (c.b a')| ≤ 1
  shBO : ∀ a m, |sh sc 3 (c.b a) (c.o m)| ≤ 1
  shOO : ∀ m m', m' ≠ m → |sh sc 4 (c.o m) (c.o m')| ≤ 1
  good : Good3 c

theorem mem_sB3 {c : Cfg3} {q : V3 × V3} (h : q ∈ c.sB) : ∃ a, q = (c.y, c.b a) := by
  simp only [Cfg3.sB, List.mem_map] at h; obtain ⟨a, _, rfl⟩ := h; exact ⟨a, rfl⟩

theorem mem_sO3 {c : Cfg3} {q : V3 × V3} (h : q ∈ c.sO) : ∃ m, q = (c.y, c.o m) := by
  simp only [Cfg3.sO, List.mem_map] at h; obtain ⟨m, _, rfl⟩ := h; exact ⟨m, rfl⟩

theorem mem_sBO3 {c : Cfg3} {q : V3 × V3} (h : q ∈ c.sBO) : ∃ a m, q = (c.b a, c.o m) := by
  simp only [Cfg3.sBO, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, _, m, _, rfl⟩ := h; exact ⟨a, m, rfl⟩

theorem mem_sOO3 {c : Cfg3} {q : V3 × V3} (h : q ∈ c.sOO) : ∃ m m', m' ≠ m ∧ q = (c.o m, c.o m') := by
  simp only [Cfg3.sOO, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h; exact ⟨p.1, p.2, mem_pairsNe hp, rfl⟩

theorem mem_sBBB {c : Cfg3} {q : V3 × V3 × V3} (h : q ∈ c.sBBB) :
    ∃ a0 a1 a2, a1 ≠ a0 ∧ a2 ≠ a0 ∧ a2 ≠ a1 ∧ q = (c.b a0, c.b a1, c.b a2) := by
  simp only [Cfg3.sBBB, List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := mem_triplesNe ht
  exact ⟨t.1, t.2.1, t.2.2, h1, h2, h3, rfl⟩

theorem mem_sBBO {c : Cfg3} {q : V3 × V3 × V3} (h : q ∈ c.sBBO) :
    ∃ a0 a1 m, a1 ≠ a0 ∧ q = (c.b a0, c.b a1, c.o m) := by
  simp only [Cfg3.sBBO, List.mem_flatMap, List.mem_map] at h
  obtain ⟨p, hp, m, _, rfl⟩ := h
  exact ⟨p.1, p.2, m, mem_pairsNe hp, rfl⟩

theorem mem_sBOO {c : Cfg3} {q : V3 × V3 × V3} (h : q ∈ c.sBOO) :
    ∃ a m1 m2, m2 ≠ m1 ∧ q = (c.b a, c.o m1, c.o m2) := by
  simp only [Cfg3.sBOO, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, _, p, hp, rfl⟩ := h
  exact ⟨a, p.1, p.2, mem_pairsNe hp, rfl⟩

theorem mem_sOOO {c : Cfg3} {q : V3 × V3 × V3} (h : q ∈ c.sOOO) :
    ∃ m0 m1 m2, m1 ≠ m0 ∧ m2 ≠ m0 ∧ m2 ≠ m1 ∧ q = (c.o m0, c.o m1, c.o m2) := by
  simp only [Cfg3.sOOO, List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := mem_triplesNe ht
  exact ⟨t.1, t.2.1, t.2.2, h1, h2, h3, rfl⟩

theorem hyp_of3 (sc : Scheme) (c : Cfg3) (s : ℝ) (SL SH M : ℚ)
    (h0 : cstOK2 sc 0 SL SH) (h1 : cstOK2 sc 1 (-1) SH)
    (h2 : cstOK2 sc 2 (-1) M) (h3 : cstOK2 sc 3 (-1) M) (h4 : cstOK2 sc 4 (-1) M)
    (hSH : SH < 1) (hM : M < 1)
    (hy : dot3 c.y c.y = 1) (hb : ∀ a, dot3 (c.b a) (c.b a) = 1) (ho : ∀ m, dot3 (c.o m) (c.o m) = 1)
    (hsB : ∀ a, dot3 c.y (c.b a) = s) (hs1 : (SL : ℝ) ≤ s) (hs2 : s ≤ SH)
    (hout : ∀ m, dot3 c.y (c.o m) ≤ s)
    (hbb : ∀ a a', a' ≠ a → dot3 (c.b a) (c.b a') ≤ M)
    (hbo : ∀ a m, dot3 (c.b a) (c.o m) ≤ M)
    (hoo : ∀ m m', m' ≠ m → dot3 (c.o m) (c.o m') ≤ M) : Hyp3 sc c s := by
  have lb := fun (u v : V3) (hu : dot3 u u = 1) (hv : dot3 v v = 1) =>
    (abs_le.mp (Thomson.Cap55.abs_dot_le' u v hu hv)).1
  have hO2 : ∀ m, dot3 c.y (c.o m) ≤ (SH : ℝ) := fun m => (hout m).trans hs2
  have hm1 : ((-1 : ℚ) : ℝ) = -1 := by norm_num
  have hSH' : (SH : ℝ) < 1 := by exact_mod_cast hSH
  have hM' : (M : ℝ) < 1 := by exact_mod_cast hM
  refine ⟨hy, hb, ho, hsB, hout,
    fun a => nx_abs2 sc 0 SL SH h0 _ (by rw [hsB a]; exact hs1) (by rw [hsB a]; exact hs2),
    fun m => nx_abs2 sc 1 (-1) SH h1 _ (by rw [hm1]; exact lb _ _ hy (ho m)) (hO2 m),
    fun a a' hne => nx_abs2 sc 2 (-1) M h2 _ (by rw [hm1]; exact lb _ _ (hb a) (hb a')) (hbb a a' hne),
    fun a m => nx_abs2 sc 3 (-1) M h3 _ (by rw [hm1]; exact lb _ _ (hb a) (ho m)) (hbo a m),
    fun m m' hne => nx_abs2 sc 4 (-1) M h4 _ (by rw [hm1]; exact lb _ _ (ho m) (ho m')) (hoo m m' hne),
    fun a => sh_abs2 sc 0 SL SH h0 _ _ (by rw [hsB a]; exact hs1) (by rw [hsB a]; exact hs2),
    fun m => sh_abs2 sc 1 (-1) SH h1 _ _ (by rw [hm1]; exact lb _ _ hy (ho m)) (hO2 m),
    fun a a' hne => sh_abs2 sc 2 (-1) M h2 _ _ (by rw [hm1]; exact lb _ _ (hb a) (hb a')) (hbb a a' hne),
    fun a m => sh_abs2 sc 3 (-1) M h3 _ _ (by rw [hm1]; exact lb _ _ (hb a) (ho m)) (hbo a m),
    fun m m' hne => sh_abs2 sc 4 (-1) M h4 _ _ (by rw [hm1]; exact lb _ _ (ho m) (ho m')) (hoo m m' hne),
    ⟨?_, fun a a' => by rw [hsB a, hsB a']⟩⟩
  intro g hg q hq
  interval_cases g
  · obtain ⟨a, rfl⟩ := mem_sB3 hq; rw [hsB a]; exact lt_of_le_of_lt hs2 hSH'
  · obtain ⟨m, rfl⟩ := mem_sO3 hq; exact lt_of_le_of_lt (hO2 m) hSH'
  · obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq; exact lt_of_le_of_lt (hbb a a' hne) hM'
  · obtain ⟨a, m, rfl⟩ := mem_sBO3 hq; exact lt_of_le_of_lt (hbo a m) hM'
  · obtain ⟨m, m', hne, rfl⟩ := mem_sOO3 hq; exact lt_of_le_of_lt (hoo m m' hne) hM'

theorem sh_samp3 (sc : Scheme) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s) (g : ℕ) (hg : g < 5) :
    ∀ q ∈ c.samp g, |sh sc g q.1 q.2| ≤ 1 := by
  intro q hq
  interval_cases g
  · obtain ⟨a, rfl⟩ := mem_sB3 hq; exact hy.shB a
  · obtain ⟨m, rfl⟩ := mem_sO3 hq; exact hy.shO m
  · obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq; exact hy.shBB a a' hne
  · obtain ⟨a, m, rfl⟩ := mem_sBO3 hq; exact hy.shBO a m
  · obtain ⟨m, m', hne, rfl⟩ := mem_sOO3 hq; exact hy.shOO m m' hne

theorem crd_samp3 (sc : Scheme) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s) (g : ℕ) (hg : g < 5) :
    ∀ q ∈ c.samp g, |(crdG3 sc c g q).1| ≤ 1 ∧ |(crdG3 sc c g q).2.1| ≤ 1 ∧ |(crdG3 sc c g q).2.2| ≤ 1 := by
  intro q hq
  interval_cases g
  · obtain ⟨a, rfl⟩ := mem_sB3 hq
    simp only [crdG3, if_pos (show (0 : ℕ) < 2 by norm_num), abs_zero, zero_le_one, and_true]; exact hy.hB a
  · obtain ⟨m, rfl⟩ := mem_sO3 hq
    simp only [crdG3, if_pos (show (1 : ℕ) < 2 by norm_num), abs_zero, zero_le_one, and_true]; exact hy.hO m
  · obtain ⟨a, a', hne, rfl⟩ := mem_sBB hq
    simp only [crdG3, if_neg (show ¬ (2 : ℕ) < 2 by norm_num)]; exact ⟨hy.hB a, hy.hB a', hy.hBB a a' hne⟩
  · obtain ⟨a, m, rfl⟩ := mem_sBO3 hq
    simp only [crdG3, if_neg (show ¬ (3 : ℕ) < 2 by norm_num)]; exact ⟨hy.hB a, hy.hO m, hy.hBO a m⟩
  · obtain ⟨m, m', hne, rfl⟩ := mem_sOO3 hq
    simp only [crdG3, if_neg (show ¬ (4 : ℕ) < 2 by norm_num)]; exact ⟨hy.hO m, hy.hO m', hy.hOO m m' hne⟩

theorem crd_tsamp3 (sc : Scheme) (hsc : SC3 sc) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (tg : ℕ) (htg : tg < 4) :
    ∀ q ∈ c.tsamp tg, |(crdTr sc q).1| ≤ 1 ∧ |(crdTr sc q).2.1| ≤ 1 ∧ |(crdTr sc q).2.2| ≤ 1 := by
  have nx3 : ∀ t, nx sc 2 t = nx sc 3 t := fun t => by unfold nx; rw [hsc.cst3]
  have nx4 : ∀ t, nx sc 2 t = nx sc 4 t := fun t => by unfold nx; rw [hsc.cst4]
  intro q hq
  interval_cases tg
  · obtain ⟨a0, a1, a2, h01, h02, h12, rfl⟩ := mem_sBBB hq
    exact ⟨hy.hBB a0 a1 h01, hy.hBB a0 a2 h02, hy.hBB a1 a2 h12⟩
  · obtain ⟨a0, a1, m, h01, rfl⟩ := mem_sBBO hq
    simp only [crdTr]; rw [nx3 (dot3 (c.b a0) (c.o m)), nx3 (dot3 (c.b a1) (c.o m))]
    exact ⟨hy.hBB a0 a1 h01, hy.hBO a0 m, hy.hBO a1 m⟩
  · obtain ⟨a, m1, m2, h12, rfl⟩ := mem_sBOO hq
    simp only [crdTr]; rw [nx3 (dot3 (c.b a) (c.o m1)), nx3 (dot3 (c.b a) (c.o m2)), nx4 (dot3 (c.o m1) (c.o m2))]
    exact ⟨hy.hBO a m1, hy.hBO a m2, hy.hOO m1 m2 h12⟩
  · obtain ⟨m0, m1, m2, h01, h02, h12, rfl⟩ := mem_sOOO hq
    simp only [crdTr]; rw [nx4, nx4, nx4]
    exact ⟨hy.hOO m0 m1 h01, hy.hOO m0 m2 h02, hy.hOO m1 m2 h12⟩

theorem box3 (sc : Scheme) (hsc : SC3 sc) (nt : ℕ) (c : Cfg3) {s : ℝ} (hy : Hyp3 sc c s)
    (limT : ℚ) (hlim1 : 1 ≤ limT)
    (hw : ∀ g < 5, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
      1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT) :
    ∀ j < 5 * sc.BLK + 4 * TBLK nt,
      |yv3 sc nt c j| ≤ (((if j < 5 * sc.BLK ∧ j % sc.BLK ≤ sc.A then limT else 1 : ℚ)) : ℝ) := by
  intro j hj
  have hT1 : (1 : ℝ) ≤ limT := by exact_mod_cast hlim1
  by_cases hj5 : j < 5 * sc.BLK
  · have hg : j / sc.BLK < 5 := by apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact hj5
    unfold yv3
    rw [if_pos hj5]
    dsimp only
    by_cases hA : j % sc.BLK ≤ sc.A
    · simp only [if_pos hA, if_pos (And.intro hj5 hA)]
      by_cases h1 : j % sc.BLK = 1
      · simp only [if_pos h1, abs_zero]; linarith
      · simp only [if_neg h1]
        apply Thomson.StarInst7.abs_avg_le _ (c.samp_ne_nil _)
        intro q hq
        obtain ⟨hw0, hd, hT⟩ := hw _ hg
        have hsq := abs_le.mp (sh_samp3 sc c hy _ hg q hq)
        have hpos := chd_pos q.1 q.2 (hy.good.1 _ hg q hq)
        have e := sh_chd sc (j / sc.BLK) (ne_of_gt hw0) q.1 q.2
        have hw0' : (0 : ℝ) < (sc.cst (j / sc.BLK)).2.2.2 := by exact_mod_cast hw0
        have hd' : (0 : ℝ) < ((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2 := by
          have : ((0 : ℚ) : ℝ) < (((sc.cst (j / sc.BLK)).2.2.1 - (sc.cst (j / sc.BLK)).2.2.2 : ℚ) : ℝ) := by
            exact_mod_cast hd
          push_cast at this; exact this
        have hchd : ((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2 ≤ chd q.1 q.2 := by
          nlinarith [mul_nonneg hw0'.le (show (0 : ℝ) ≤ sh sc (j / sc.BLK) q.1 q.2 + 1 by linarith [hsq.1])]
        have hT' : (1 : ℝ) / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) ≤ limT := by
          have : (((1 / ((sc.cst (j / sc.BLK)).2.2.1 - (sc.cst (j / sc.BLK)).2.2.2) : ℚ)) : ℝ) ≤ ((limT : ℚ) : ℝ) := by
            exact_mod_cast hT
          push_cast at this; exact this
        rw [abs_div, abs_of_pos hpos]
        have hc := cheb_abs_le _ (sh_samp3 sc c hy _ hg q hq) (j % sc.BLK)
        calc |cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2)| / chd q.1 q.2 ≤ 1 / chd q.1 q.2 := by
              rw [div_le_div_iff_of_pos_right hpos]; exact hc
          _ ≤ 1 / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) :=
              one_div_le_one_div_of_le hd' hchd
          _ ≤ limT := hT'
    · simp only [if_neg hA, if_neg (show ¬ (j < 5 * sc.BLK ∧ j % sc.BLK ≤ sc.A) by tauto)]
      push_cast
      apply Thomson.StarInst7.abs_avg_le _ (c.samp_ne_nil _)
      intro q hq
      obtain ⟨a, b, c'⟩ := crd_samp3 sc c hy _ hg q hq
      exact Thomson.StarInst7.m3_abs_le _ _ _ _ a b c'
  · unfold yv3
    rw [if_neg hj5, if_pos hj, if_neg (show ¬ (j < 5 * sc.BLK ∧ j % sc.BLK ≤ sc.A) by tauto)]
    dsimp only
    push_cast
    have htg : (j - 5 * sc.BLK) / TBLK nt < 4 := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; omega
    apply Thomson.StarInst7.abs_avg_le _ (c.tsamp_ne_nil _)
    intro q hq
    obtain ⟨a, b, c'⟩ := crd_tsamp3 sc hsc c hy _ htg q hq
    exact Thomson.StarInst7.m3_abs_le _ _ _ _ a b c'

theorem yv3_T0 (sc : Scheme) (nt : ℕ) (c : Cfg3) (g : ℕ) (hg : g < 5) :
    yv3 sc nt c (g * sc.BLK) = avg (c.samp g) (fun q => 1 / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have hlt : g * sc.BLK < 5 * sc.BLK := by nlinarith
  have e1 : g * sc.BLK / sc.BLK = g := Nat.mul_div_cancel _ hB
  have e2 : g * sc.BLK % sc.BLK = 0 := by simp
  unfold yv3
  rw [if_pos hlt]
  dsimp only
  rw [e1, e2, if_pos (Nat.zero_le _), if_neg (show ¬ (0 : ℕ) = 1 by norm_num)]
  apply avg_congr; intro q _; rw [cheb_zero]

theorem obj_eval3 (sc : Scheme) (nt : ℕ) (y : ℕ → ℝ) :
    Thomson.DualCert.lev ((List.range (5 * sc.BLK + 4 * TBLK nt)).map
      (fun j => if j = 2 * sc.BLK then (3 : ℚ) else if j = 3 * sc.BLK then 24
                else if j = 4 * sc.BLK then 28 else 0)) y 0 =
      3 * y (2 * sc.BLK) + 24 * y (3 * sc.BLK) + 28 * y (4 * sc.BLK) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  set N := 5 * sc.BLK + 4 * TBLK nt
  rw [Thomson.DualCert.lev_eq_sum]
  simp only [List.length_map, List.length_range, zero_add]
  have hsplit : ∀ k ∈ range N,
      ((((List.range N).map (fun j => if j = 2 * sc.BLK then (3 : ℚ) else if j = 3 * sc.BLK then 24
        else if j = 4 * sc.BLK then 28 else 0)).getD k 0 : ℝ) * y k) =
      (if k = 2 * sc.BLK then 3 * y (2 * sc.BLK) else 0) +
      (if k = 3 * sc.BLK then 24 * y (3 * sc.BLK) else 0) +
      (if k = 4 * sc.BLK then 28 * y (4 * sc.BLK) else 0) := by
    intro k hk
    rw [Thomson.StarInst7.getD_map_range _ _ _ (Finset.mem_range.mp hk)]
    by_cases h2 : k = 2 * sc.BLK
    · subst h2; simp [show ¬ 2 * sc.BLK = 3 * sc.BLK by omega, show ¬ 2 * sc.BLK = 4 * sc.BLK by omega]
    · by_cases h3 : k = 3 * sc.BLK
      · subst h3; simp [show ¬ 3 * sc.BLK = 2 * sc.BLK by omega, show ¬ 3 * sc.BLK = 4 * sc.BLK by omega]
      · by_cases h4 : k = 4 * sc.BLK
        · subst h4; simp [show ¬ 4 * sc.BLK = 2 * sc.BLK by omega, show ¬ 4 * sc.BLK = 3 * sc.BLK by omega]
        · simp [h2, h3, h4]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (range N) (2 * sc.BLK), Finset.sum_ite_eq' (range N) (3 * sc.BLK),
      Finset.sum_ite_eq' (range N) (4 * sc.BLK),
      if_pos (Finset.mem_range.mpr (by omega)),
      if_pos (Finset.mem_range.mpr (by omega)),
      if_pos (Finset.mem_range.mpr (by omega))]

theorem energy3 (sc : Scheme) (nt : ℕ) (c : Cfg3) :
    3 * yv3 sc nt c (2 * sc.BLK) + 24 * yv3 sc nt c (3 * sc.BLK) + 28 * yv3 sc nt c (4 * sc.BLK) =
      (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then 1 / chd (c.b a) (c.b a') else 0) / 2 +
      (∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (c.b a) (c.o m)) +
      (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then 1 / chd (c.o m) (c.o m') else 0) / 2 := by
  rw [yv3_T0 sc nt c 2 (by norm_num), yv3_T0 sc nt c 3 (by norm_num), yv3_T0 sc nt c 4 (by norm_num),
      show c.samp 2 = c.sBB from rfl, show c.samp 3 = c.sBO from rfl, show c.samp 4 = c.sOO from rfl,
      Cfg3.avg_sBB, Cfg3.avg_sBO, Cfg3.avg_sOO]
  ring

end Thomson.Cap3
