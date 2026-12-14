import RadiusCover
import census_bridge.triangulation.Core
import census_bridge.BoundaryRegistration
import Mathlib


/-! # Exact SDP dual certificates as kernel data (generic algebraic layer, unpacked rows)

Variant of DualCertL: the row of entry `(i,j)` (`i ≤ j`) is the matrix entry `M_ij` itself (no `√2`
packing); the dual of a block is `A/r2` with `A = L Lᵀ / 4^40`, i.e. weights `A_ii/r2` on the diagonal
and `2 A_ij/r2` off the diagonal.

Claude, 2026-12-11. A pencil row is a sparse list `(column, coefficient)`; column 0 is the constant,
column `j+1` the variable `y j`. A PSD block carries rows `rows[j][i]` (`i ≤ j`, packed with the `√2`
convention: `M_ii = row value`, `M_ij = row value/√2`) and an integer factor `L`; its dual is
`A = L Lᵀ / 4^S` (exactly PSD), packed as `A_ij` off the diagonal and `A_ii / r` on it (`r ≤ √2`).
Nonnegative rows carry their dual weight directly. The column sums `co = Pᵀ z` are computed in the kernel
by merging sorted rows into a list. Main result `bound_of_cert`. No `sorry`, no `native_decide`. -/

namespace Thomson.DualCert
open Finset

abbrev Row := List (ℕ × ℚ)

noncomputable def rval (r : Row) (x : ℕ → ℝ) : ℝ := (r.map (fun e => (e.2 : ℝ) * x e.1)).sum

/-! ## Linear forms as lists and the merge -/

noncomputable def lev : List ℚ → (ℕ → ℝ) → ℕ → ℝ
  | [], _, _ => 0
  | c :: cs, x, i => (c : ℝ) * x i + lev cs x (i + 1)

def addRow : List ℚ → ℕ → ℚ → Row → List ℚ
  | [], _, _, _ => []
  | c :: cs, i, z, [] => c :: cs
  | c :: cs, i, z, (c', v) :: rest =>
      if c' = i then (c + z * v) :: addRow cs (i + 1) z rest else c :: addRow cs (i + 1) z ((c', v) :: rest)

/-- Row admissible from index `i` inside a list of length `len`: strictly increasing columns in `[i, i+len)`. -/
def adm : Row → ℕ → ℕ → Bool
  | [], _, _ => true
  | (c, _) :: rest, i, len => decide (i ≤ c) && decide (c < i + len) && adm rest (c + 1) (i + len - (c + 1))

theorem addRow_lev : ∀ (co : List ℚ) (i : ℕ) (z : ℚ) (row : Row) (x : ℕ → ℝ),
    adm row i co.length = true → lev (addRow co i z row) x i = lev co x i + z * rval row x := by
  intro co
  induction co with
  | nil =>
    intro i z row x h
    cases row with
    | nil => simp [addRow, lev, rval]
    | cons e rest =>
      obtain ⟨c, v⟩ := e
      simp [adm] at h <;> omega
  | cons c cs ih =>
    intro i z row x h
    cases row with
    | nil => simp [addRow, lev, rval]
    | cons e rest =>
      obtain ⟨c', v⟩ := e
      simp only [adm, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      by_cases hc : c' = i
      · subst hc
        have hr : adm rest (c' + 1) cs.length = true := by
          have : c' + (cs.length + 1) - (c' + 1) = cs.length := by omega
          rw [this] at h3; exact h3
        simp only [addRow, lev, ↓reduceIte]
        rw [ih (c' + 1) z rest x hr]
        simp only [rval, List.map_cons, List.sum_cons]
        push_cast; ring
      · have hr : adm ((c', v) :: rest) (i + 1) cs.length = true := by
          simp only [adm, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : i + 1 + cs.length - (c' + 1) = i + (cs.length + 1) - (c' + 1) := by omega
          rw [this]; exact h3
        simp only [addRow, if_neg hc, lev]
        rw [ih (i + 1) z ((c', v) :: rest) x hr]
        ring

theorem addRow_length : ∀ (co : List ℚ) (i : ℕ) (z : ℚ) (row : Row), (addRow co i z row).length = co.length := by
  intro co
  induction co with
  | nil => intro i z row; cases row <;> simp [addRow]
  | cons c cs ih =>
    intro i z row
    cases row with
    | nil => simp [addRow]
    | cons e rest =>
      obtain ⟨c', v⟩ := e
      by_cases hc : c' = i <;> simp [addRow, hc, ih]

def foldCo (ps : List (ℚ × Row)) (co : List ℚ) : List ℚ := ps.foldl (fun co p => addRow co 0 p.1 p.2) co

def allAdm (ps : List (ℚ × Row)) (len : ℕ) : Bool := ps.all (fun p => adm p.2 0 len)

theorem foldCo_lev : ∀ (ps : List (ℚ × Row)) (co : List ℚ) (x : ℕ → ℝ), allAdm ps co.length = true →
    lev (foldCo ps co) x 0 = lev co x 0 + (ps.map (fun p => (p.1 : ℝ) * rval p.2 x)).sum := by
  intro ps
  induction ps with
  | nil => intro co x _; simp [foldCo]
  | cons p ps ih =>
    intro co x h
    simp only [allAdm, List.all_cons, Bool.and_eq_true] at h
    have h2 : allAdm ps (addRow co 0 p.1 p.2).length = true := by
      rw [addRow_length]; exact h.2
    have := ih (addRow co 0 p.1 p.2) x h2
    simp only [foldCo, List.foldl_cons] at this ⊢
    rw [this, addRow_lev co 0 p.1 p.2 x h.1]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem lev_zeros (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : lev (List.replicate n 0) x i = 0 := by
  induction n generalizing i with
  | zero => simp [lev]
  | succ n ih => simp [List.replicate_succ, lev, ih]

theorem lev_eq_sum : ∀ (co : List ℚ) (x : ℕ → ℝ) (i : ℕ),
    lev co x i = ∑ k ∈ range co.length, (co.getD k 0 : ℝ) * x (i + k) := by
  intro co
  induction co with
  | nil => intro x i; simp [lev]
  | cons c cs ih =>
    intro x i
    rw [lev, ih x (i + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have : ∑ k ∈ range cs.length, (cs.getD k 0 : ℝ) * x (i + 1 + k) =
        ∑ k ∈ range cs.length, (cs.getD k 0 : ℝ) * x (i + (k + 1)) :=
      Finset.sum_congr rfl (fun k _ => by rw [show i + 1 + k = i + (k + 1) by ring])
    rw [this]; ring


theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ## PSD blocks -/

/-- A packed PSD block: `rows[j][i]` (`i ≤ j`) and an integer factor `L` (`n × n`).
The rows use local column indices; local column `k` is the global column `cols[k]`. -/
structure PB where
  n : ℕ
  L : List (List ℤ)
  rows : List (List Row)
  cols : List ℕ

def S4 : ℚ := 4 ^ 40
/-- `⌊√(2^129)⌋ / 2^64 ≤ √2`. -/
def r2 : ℚ := 26087635650665564424 / 18446744073709551616

def prow (b : PB) (i j : ℕ) : Row := (b.rows.getD j []).getD i []
def Lrow (b : PB) (i : ℕ) : List ℤ := b.L.getD i []
def Aq (b : PB) (i j : ℕ) : ℚ := ((List.zipWith (· * ·) (Lrow b i) (Lrow b j)).sum : ℤ) / S4
def zq (b : PB) (i j : ℕ) : ℚ := if i = j then Aq b i i / r2 else 2 * Aq b i j / r2
def pairs (b : PB) : List (ℚ × Row) :=
  (List.range b.n).flatMap (fun j => (List.range (j + 1)).map (fun i => (zq b i j, prow b i j)))
def shapeOK (b : PB) : Bool := b.L.all (fun r => r.length == b.n) && b.L.length == b.n

/-- The (symmetric) block matrix seen by the pencil: entry `(i,j)` is the row `rows[max][min]`. -/
noncomputable def Mf (b : PB) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then rval (prow b i j) x else rval (prow b j i) x

def PSDn (M : ℕ → ℕ → ℝ) (n : ℕ) : Prop := ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * M i j * v j

theorem r2_pos : (0 : ℝ) < (r2 : ℝ) := by unfold r2; norm_num
theorem r2_le : (r2 : ℝ) ≤ √2 := by
  rw [Real.le_sqrt (by exact_mod_cast r2_pos.le) (by norm_num)]
  have : r2 ^ 2 ≤ 2 := by unfold r2; norm_num
  exact_mod_cast this

theorem zipWith_sum (l1 l2 : List ℤ) (n : ℕ) (h1 : l1.length = n) (h2 : l2.length = n) :
    (((List.zipWith (· * ·) l1 l2).sum : ℤ) : ℝ) = ∑ t ∈ range n, (l1.getD t 0 : ℝ) * (l2.getD t 0 : ℝ) := by
  induction l1 generalizing l2 n with
  | nil => subst h1; simp
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at h1 h2; omega
    | cons b l2 =>
      subst h1
      simp only [List.length_cons, add_left_inj] at h2
      rw [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        Int.cast_add, Int.cast_mul, ih l2 l1.length rfl h2]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem Aq_real (b : PB) (hb : shapeOK b = true) {i j : ℕ} (hi : i < b.n) (hj : j < b.n) :
    (Aq b i j : ℝ) = (∑ t ∈ range b.n, ((Lrow b i).getD t 0 : ℝ) * ((Lrow b j).getD t 0 : ℝ)) / (S4 : ℝ) := by
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hl : ∀ k < b.n, (Lrow b k).length = b.n := by
    intro k hk; unfold Lrow
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hb1 _ (List.getElem_mem _)
  unfold Aq
  rw [Rat.cast_div, Rat.cast_intCast, zipWith_sum _ _ b.n (hl i hi) (hl j hj)]

theorem zw_comm (l1 l2 : List ℤ) : List.zipWith (· * ·) l1 l2 = List.zipWith (· * ·) l2 l1 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons a l1 ih =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp only [List.zipWith_cons_cons, ih l2, mul_comm a b]

theorem Aq_symm (b : PB) (i j : ℕ) : Aq b i j = Aq b j i := by
  unfold Aq; rw [zw_comm]

theorem sum_flatMap' {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    first
    | simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    | simp [List.flatMap, List.sum_append, ih]

/-- Symmetric double sums. -/
theorem sym_sum (g : ℕ → ℕ → ℝ) (hg : ∀ i j, g i j = g j i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, g i j = ∑ j ∈ range n, (g j j + 2 * ∑ i ∈ range j, g i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => g j j + 2 * ∑ i ∈ range j, g i j)]
    simp only [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih]
    have : ∑ x ∈ range n, g n x = ∑ i ∈ range n, g i n := Finset.sum_congr rfl (fun i _ => hg n i)
    rw [this]; ring

theorem pairs_sum (b : PB) (x : ℕ → ℝ) :
    ((pairs b).map (fun p => (p.1 : ℝ) * rval p.2 x)).sum =
      ∑ j ∈ range b.n, ∑ i ∈ range (j + 1), (zq b i j : ℝ) * rval (prow b i j) x := by
  unfold pairs
  rw [List.map_flatMap, sum_flatMap', list_range_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [List.map_map, list_range_sum]
  rfl

theorem block_pair_nonneg (b : PB) (hb : shapeOK b = true) (x : ℕ → ℝ) (hM : PSDn (Mf b x) b.n) :
    0 ≤ ((pairs b).map (fun p => (p.1 : ℝ) * rval p.2 x)).sum := by
  rw [pairs_sum]
  set n := b.n
  have hS : (0 : ℝ) < (S4 : ℝ) := by unfold S4; norm_num
  set A : ℕ → ℕ → ℝ := fun i j => (Aq b i j : ℝ)
  have hAsym : ∀ i j, A i j = A j i := fun i j => by simp only [A]; rw [Aq_symm]
  have hMsym : ∀ i j, Mf b x i j = Mf b x j i := by
    intro i j; unfold Mf
    rcases lt_trichotomy i j with h | h | h
    · simp [h.le, not_le.mpr h]
    · subst h; rfl
    · simp [h.le, not_le.mpr h]
  -- Σ A M ≥ 0
  have hAM : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, A i j * Mf b x i j := by
    have e : ∑ i ∈ range n, ∑ j ∈ range n, A i j * Mf b x i j =
        (∑ t ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n,
          ((Lrow b i).getD t 0 : ℝ) * Mf b x i j * ((Lrow b j).getD t 0 : ℝ)) / (S4 : ℝ) := by
      rw [Finset.sum_div]
      calc _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range n,
            ((Lrow b i).getD t 0 : ℝ) * Mf b x i j * ((Lrow b j).getD t 0 : ℝ) / (S4 : ℝ) := by
            apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
            simp only [A]
            rw [Aq_real b hb (Finset.mem_range.mp hi) (Finset.mem_range.mp hj), Finset.sum_div, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _; ring
        _ = ∑ i ∈ range n, ∑ t ∈ range n, ∑ j ∈ range n,
            ((Lrow b i).getD t 0 : ℝ) * Mf b x i j * ((Lrow b j).getD t 0 : ℝ) / (S4 : ℝ) := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = ∑ t ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n,
            ((Lrow b i).getD t 0 : ℝ) * Mf b x i j * ((Lrow b j).getD t 0 : ℝ) / (S4 : ℝ) := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro t _
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_div]
    rw [e]
    exact div_nonneg (Finset.sum_nonneg (fun t _ => hM (fun i => ((Lrow b i).getD t 0 : ℝ)))) hS.le
  have hsplit := sym_sum (fun i j => A i j * Mf b x i j) (fun i j => by simp only; rw [hAsym, hMsym]) n
  have key : ∀ j ∈ range n, ∑ i ∈ range (j + 1), (zq b i j : ℝ) * rval (prow b i j) x =
      (A j j * Mf b x j j + 2 * ∑ i ∈ range j, A i j * Mf b x i j) / (r2 : ℝ) := by
    intro j _
    rw [Finset.sum_range_succ]
    have hz : ∀ i ∈ range j, (zq b i j : ℝ) * rval (prow b i j) x = 2 * (A i j * Mf b x i j) / (r2 : ℝ) := by
      intro i hi
      have hij : i < j := Finset.mem_range.mp hi
      simp only [zq, if_neg (Nat.ne_of_lt hij), Mf, if_pos hij.le, A]
      push_cast; ring
    rw [Finset.sum_congr rfl hz]
    have hzd : (zq b j j : ℝ) = A j j / (r2 : ℝ) := by simp only [zq, if_pos rfl, A]; push_cast; ring
    have hd : rval (prow b j j) x = Mf b x j j := by simp only [Mf, le_refl, if_true]
    rw [hzd, hd, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_div, ← hsplit]
  exact div_nonneg hAM r2_pos.le

/-! ## The certificate and the main bound -/

/-- An exact dual certificate: PSD blocks, nonnegative rows with their weights, the objective
`obj` (variables `y 0 … y (nv-1)`), the box `|y j| ≤ lim j`, and the claimed lower bound. -/
structure Cert where
  psd : List PB
  nn : List (ℚ × Row)
  obj : List ℚ
  lim : List ℚ
  claim : ℚ

/-- The block's variables: local column `k` is global column `cols[k]`. -/
noncomputable def loc (b : PB) (x : ℕ → ℝ) : ℕ → ℝ := fun k => x (b.cols.getD k 0)

/-- Local column sums of a block, and the same as a global sparse row. -/
def blkLoc (b : PB) : List ℚ := foldCo (pairs b) (List.replicate b.cols.length 0)
def blkRow (b : PB) : Row := b.cols.zip (blkLoc b)

/-- Global column sums: each block is folded in its own (short) local coordinates and then added once. -/
def coL (bs : List PB) (base : List ℚ) : List ℚ := bs.foldr (fun b acc => addRow acc 0 1 (blkRow b)) base

/-- Zero linear form of the right length (built without computing a length in the kernel). -/
def zl (c : Cert) : List ℚ := 0 :: c.obj.map (fun _ => (0 : ℚ))

theorem map_zero_eq (l : List ℚ) : l.map (fun _ => (0 : ℚ)) = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem zl_eq (c : Cert) : zl c = List.replicate (c.obj.length + 1) 0 := by
  unfold zl; rw [map_zero_eq, List.replicate_succ]

/-- Admissibility against a list (tail-recursive in the kernel). -/
def admW : Row → ℕ → List ℚ → Bool
  | [], _, _ => true
  | _ :: _, _, [] => false
  | (c, v) :: rest, i, _ :: l =>
      if c = i then admW rest (i + 1) l else if i < c then admW ((c, v) :: rest) (i + 1) l else false

theorem admW_adm : ∀ (l : List ℚ) (r : Row) (i : ℕ), admW r i l = true → adm r i l.length = true := by
  intro l
  induction l with
  | nil =>
    intro r i h
    cases r with
    | nil => rfl
    | cons e r => simp [admW] at h
  | cons x l ih =>
    intro r i h
    cases r with
    | nil => rfl
    | cons e rest =>
      obtain ⟨c, v⟩ := e
      simp only [admW] at h
      split_ifs at h with h1 h2
      · subst h1
        have := ih rest (c + 1) h
        simp only [adm, Bool.and_eq_true, decide_eq_true_eq, List.length_cons]
        refine ⟨⟨le_refl _, by omega⟩, ?_⟩
        rwa [show c + (l.length + 1) - (c + 1) = l.length by omega]
      · have := ih ((c, v) :: rest) (i + 1) h
        simp only [adm, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at this ⊢
        obtain ⟨⟨h3, h4⟩, h5⟩ := this
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rwa [show i + (l.length + 1) - (c + 1) = i + 1 + l.length - (c + 1) by omega]

def lenEq : List ℚ → List ℚ → Bool
  | [], [] => true
  | _ :: a, _ :: b => lenEq a b
  | _, _ => false

theorem lenEq_len : ∀ (a b : List ℚ), lenEq a b = true → a.length = b.length
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by simp only [lenEq] at h; simp [lenEq_len a b h]
  | [], _ :: _, h => by simp [lenEq] at h
  | _ :: _, [], h => by simp [lenEq] at h

def coOf (c : Cert) : List ℚ := coL c.psd (foldCo c.nn (zl c))

def costL : List ℚ → List ℚ → List ℚ → ℚ
  | o :: os, c :: cs, l :: ls => |o - c| * l + costL os cs ls
  | _, _, _ => 0

theorem costL_split : ∀ (n : ℕ) (os cs ls : List ℚ),
    costL os cs ls = costL (os.take n) (cs.take n) (ls.take n) + costL (os.drop n) (cs.drop n) (ls.drop n) := by
  intro n
  induction n with
  | zero => intro os cs ls; simp [costL]
  | succ n ih =>
    intro os cs ls
    cases os with
    | nil => simp [costL]
    | cons o os =>
      cases cs with
      | nil => simp [costL]
      | cons c cs =>
        cases ls with
        | nil => simp [costL]
        | cons l ls =>
          simp only [List.take_succ_cons, List.drop_succ_cons, costL]
          rw [ih os cs ls]; ring

/-- The residual cost in chunks of 64 (bounded recursion depth in the kernel). -/
def costC : ℕ → List ℚ → List ℚ → List ℚ → ℚ
  | 0, os, cs, ls => costL os cs ls
  | f + 1, os, cs, ls => costL (os.take 64) (cs.take 64) (ls.take 64) + costC f (os.drop 64) (cs.drop 64) (ls.drop 64)

theorem costC_eq : ∀ (f : ℕ) (os cs ls : List ℚ), costC f os cs ls = costL os cs ls
  | 0, _, _, _ => rfl
  | f + 1, os, cs, ls => by rw [costC, costC_eq f, ← costL_split]

def tailOK (c : Cert) : List ℚ → Bool
  | [] => false
  | c0 :: cs => decide (c.claim ≤ -c0 - costC 256 c.obj cs c.lim)

def check (c : Cert) : Bool :=
  c.psd.all shapeOK && c.nn.all (fun p => decide (0 ≤ p.1)) &&
    c.psd.all (fun b => allAdm (pairs b) b.cols.length && admW (blkRow b) 0 (zl c)) &&
    c.nn.all (fun p => admW p.2 0 (zl c)) && lenEq c.lim c.obj && tailOK c (coOf c)

/-- Column 0 is the constant 1, column `k+1` is `y k`. -/
noncomputable def ext (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => y k

theorem foldCo_length : ∀ (ps : List (ℚ × Row)) (co : List ℚ), (foldCo ps co).length = co.length := by
  intro ps
  induction ps with
  | nil => intro co; rfl
  | cons p ps ih =>
    intro co
    have := ih (addRow co 0 p.1 p.2)
    simp only [foldCo, List.foldl_cons] at this ⊢
    rw [this, addRow_length]

theorem lev_ext : ∀ (cs : List ℚ) (y : ℕ → ℝ) (i : ℕ), lev cs (ext y) (i + 1) = lev cs y i := by
  intro cs
  induction cs with
  | nil => intro y i; rfl
  | cons c cs ih =>
    intro y i
    simp only [lev]
    rw [ih]
    rfl

theorem lev_shift : ∀ (cs : List ℚ) (f : ℕ → ℝ) (i : ℕ), lev cs f (i + 1) = lev cs (fun k => f (k + 1)) i := by
  intro cs
  induction cs with
  | nil => intro f i; rfl
  | cons c cs ih =>
    intro f i
    simp only [lev]
    rw [ih f (i + 1)]

theorem rval_zip : ∀ (cols : List ℕ) (vals : List ℚ) (x : ℕ → ℝ), cols.length = vals.length →
    rval (cols.zip vals) x = lev vals (fun k => x (cols.getD k 0)) 0 := by
  intro cols
  induction cols with
  | nil =>
    intro vals x h
    cases vals with
    | nil => simp [rval, lev]
    | cons _ _ => simp at h
  | cons c cs ih =>
    intro vals x h
    cases vals with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, add_left_inj] at h
      have e1 : rval ((c :: cs).zip (v :: vs)) x = (v : ℝ) * x c + rval (cs.zip vs) x := by
        simp [rval, List.zip_cons_cons]
      rw [e1, ih vs x h]
      show _ = (v : ℝ) * x ((c :: cs).getD 0 0) + lev vs (fun k => x ((c :: cs).getD k 0)) (0 + 1)
      rw [lev_shift]
      simp

theorem coL_spec (m : ℕ) (x : ℕ → ℝ) : ∀ (bs : List PB) (base : List ℚ), base.length = m →
    (∀ b ∈ bs, allAdm (pairs b) b.cols.length = true ∧ adm (blkRow b) 0 m = true) →
    (coL bs base).length = m ∧
    lev (coL bs base) x 0 = lev base x 0 +
      (bs.map (fun b => ((pairs b).map (fun p => (p.1 : ℝ) * rval p.2 (loc b x))).sum)).sum := by
  intro bs
  induction bs with
  | nil => intro base hb _; simp [coL, hb]
  | cons b bs ih =>
    intro base hb ha
    obtain ⟨h1, h2⟩ := ih base hb (fun b' hb' => ha b' (List.mem_cons_of_mem _ hb'))
    obtain ⟨hA, hR⟩ := ha b (List.mem_cons_self ..)
    have hc : coL (b :: bs) base = addRow (coL bs base) 0 1 (blkRow b) := rfl
    have hlenL : (blkLoc b).length = b.cols.length := by
      unfold blkLoc; rw [foldCo_length, List.length_replicate]
    have hL := foldCo_lev (pairs b) (List.replicate b.cols.length 0) (loc b x)
      (by rw [List.length_replicate]; exact hA)
    rw [lev_zeros, zero_add] at hL
    have hz : rval (blkRow b) x = lev (blkLoc b) (loc b x) 0 := by
      unfold blkRow; rw [rval_zip _ _ x hlenL.symm]; rfl
    rw [hc]
    refine ⟨by rw [addRow_length, h1], ?_⟩
    rw [addRow_lev (coL bs base) 0 1 (blkRow b) x (by rw [h1]; exact hR), h2, hz]
    have hL' : lev (blkLoc b) (loc b x) 0 = ((pairs b).map (fun p => (p.1 : ℝ) * rval p.2 (loc b x))).sum := hL
    rw [hL', List.map_cons, List.sum_cons]
    push_cast; ring

theorem cost_le : ∀ (os cs ls : List ℚ) (y : ℕ → ℝ) (i : ℕ), os.length = cs.length → ls.length = os.length →
    (∀ j < os.length, |y (i + j)| ≤ (ls.getD j 0 : ℝ)) →
    lev cs y i - (costL os cs ls : ℝ) ≤ lev os y i := by
  intro os
  induction os with
  | nil =>
    intro cs ls y i h1 _ _
    cases cs with
    | nil => simp [lev, costL]
    | cons _ _ => simp at h1
  | cons o os ih =>
    intro cs ls y i h1 h2 h3
    cases cs with
    | nil => simp at h1
    | cons c cs =>
      cases ls with
      | nil => simp at h2
      | cons l ls =>
        simp only [List.length_cons, add_left_inj] at h1 h2
        have h3' : ∀ j < os.length, |y (i + 1 + j)| ≤ (ls.getD j 0 : ℝ) := by
          intro j hj
          have := h3 (j + 1) (by simp; omega)
          rw [show i + (j + 1) = i + 1 + j by ring] at this
          simpa using this
        have ih' := ih cs ls y (i + 1) h1 h2 h3'
        have hy : |y i| ≤ (l : ℝ) := by
          have := h3 0 (by simp)
          simpa using this
        have key : ((c : ℝ) - o) * y i ≤ |(o : ℝ) - c| * l := by
          calc ((c : ℝ) - o) * y i ≤ |((c : ℝ) - o) * y i| := le_abs_self _
            _ = |(o : ℝ) - c| * |y i| := by rw [abs_mul, abs_sub_comm]
            _ ≤ |(o : ℝ) - c| * l := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        simp only [lev, costL]
        push_cast
        linarith

theorem bound_of_cert (c : Cert) (hc : check c = true) (y : ℕ → ℝ)
    (hpsd : ∀ b ∈ c.psd, PSDn (Mf b (loc b (ext y))) b.n)
    (hnn : ∀ p ∈ c.nn, 0 ≤ rval p.2 (ext y))
    (hy : ∀ j < c.obj.length, |y j| ≤ (c.lim.getD j 0 : ℝ)) :
    (c.claim : ℝ) ≤ lev c.obj y 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs, hw⟩, ha0⟩, hn0⟩, hl0⟩, ht⟩ := hc
  set m := c.obj.length + 1
  have hz : zl c = List.replicate m 0 := zl_eq c
  have ha : ∀ b ∈ c.psd, allAdm (pairs b) b.cols.length = true ∧ adm (blkRow b) 0 m = true := by
    intro b hb
    refine ⟨(ha0 b hb).1, ?_⟩
    have := admW_adm _ _ _ (ha0 b hb).2
    rwa [hz, List.length_replicate] at this
  have hn : allAdm c.nn m = true := by
    unfold allAdm; rw [List.all_eq_true]; intro p hp
    have := admW_adm _ _ _ (hn0 p hp)
    rwa [hz, List.length_replicate] at this
  have hl : c.lim.length = c.obj.length := lenEq_len _ _ hl0
  have hco : coOf c = coL c.psd (foldCo c.nn (List.replicate m 0)) := by unfold coOf; rw [hz]
  rw [hco] at ht
  have hN := foldCo_lev c.nn (List.replicate m 0) (ext y) (by rw [List.length_replicate]; exact hn)
  rw [lev_zeros, zero_add] at hN
  have hNl : (foldCo c.nn (List.replicate m 0)).length = m := by rw [foldCo_length, List.length_replicate]
  obtain ⟨hlen, hlev⟩ := coL_spec m (ext y) c.psd _ hNl ha
  have hP1 : 0 ≤ (c.psd.map (fun b => ((pairs b).map (fun p => (p.1 : ℝ) * rval p.2 (loc b (ext y)))).sum)).sum := by
    apply List.sum_nonneg
    intro t ht'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht'
    exact block_pair_nonneg b (hs b hb) (loc b (ext y)) (hpsd b hb)
  have hP2 : 0 ≤ (c.nn.map (fun p => (p.1 : ℝ) * rval p.2 (ext y))).sum := by
    apply List.sum_nonneg
    intro t ht'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht'
    exact mul_nonneg (by exact_mod_cast hw p hp) (hnn p hp)
  rw [hN] at hlev
  have hpos : 0 ≤ lev (coL c.psd (foldCo c.nn (List.replicate m 0))) (ext y) 0 := by
    rw [hlev]; linarith
  have hlen' : (coL c.psd (foldCo c.nn (List.replicate m 0))).length = m := hlen
  generalize coL c.psd (foldCo c.nn (List.replicate m 0)) = co at hlen' ht hpos
  cases co with
  | nil => simp at hlen'
  | cons c0 cs =>
    simp only [tailOK, decide_eq_true_eq, costC_eq] at ht
    simp only [List.length_cons, m, add_left_inj] at hlen'
    have h1 : lev (c0 :: cs) (ext y) 0 = (c0 : ℝ) + lev cs y 0 := by
      show (c0 : ℝ) * ext y 0 + lev cs (ext y) (0 + 1) = _
      rw [lev_ext]
      simp [ext]
    have h2 := cost_le c.obj cs c.lim y 0 hlen'.symm hl (fun j hj => by rw [zero_add]; exact hy j hj)
    have h3 : (c.claim : ℝ) ≤ -(c0 : ℝ) - (costL c.obj cs c.lim : ℝ) := by exact_mod_cast ht
    linarith

/-! ## A synthetic check: `[[1, y], [y, 1]] ⪰ 0` and `|y| ≤ 2` give `-3 ≤ y`. -/

def tcert : Cert where
  psd := [⟨2, [[2 ^ 40, 0], [2 ^ 40, 0]], [[[(0, 1)]], [[(1, 1)], [(0, 1)]]], [0, 1]⟩]
  nn := []
  obj := [1]
  lim := [2]
  claim := -3

theorem tcert_ok : check tcert = true := by decide +kernel

example (y : ℕ → ℝ)
    (h : PSDn (Mf ⟨2, [[2 ^ 40, 0], [2 ^ 40, 0]], [[[(0, 1)]], [[(1, 1)], [(0, 1)]]], [0, 1]⟩
      (loc ⟨2, [[2 ^ 40, 0], [2 ^ 40, 0]], [[[(0, 1)]], [[(1, 1)], [(0, 1)]]], [0, 1]⟩ (ext y))) 2)
    (hy : |y 0| ≤ 2) : (-3 : ℝ) ≤ y 0 := by
  have := bound_of_cert tcert tcert_ok y (by simpa [tcert] using h) (by simp [tcert])
    (by intro j hj; simp [tcert] at hj; subst hj; simpa [tcert] using hy)
  simpa [tcert, lev] using this

end Thomson.DualCert


/-! # Semantic layer, part 1: Chebyshev series algebra and averaged outer products

Claude, 2026-12-11. Sparse Chebyshev series in one and three variables (lists of `(index, ℚ)`; no
normalisation needed since evaluation is linear), verified products, and the generic fact that an
average of weighted outer products with nonnegative (grouped) weights is positive semidefinite.
No `sorry`, no `native_decide`. -/

namespace Thomson.Sem
open Finset
open Thomson.DualCert (Row rval PSDn)

noncomputable def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * cheb (n + 1) x - cheb n x

theorem cheb_succ_succ (n : ℕ) (x : ℝ) : cheb (n + 2) x = 2 * x * cheb (n + 1) x - cheb n x := rfl

theorem two_x_cheb (n : ℕ) (x : ℝ) : 2 * x * cheb (n + 1) x = cheb (n + 2) x + cheb n x := by
  rw [cheb_succ_succ]; ring

theorem cheb_mul (x : ℝ) (n m : ℕ) (h : n ≤ m) :
    2 * cheb m x * cheb n x = cheb (m + n) x + cheb (m - n) x := by
  have key : ∀ n, (∀ m, n ≤ m → 2 * cheb m x * cheb n x = cheb (m + n) x + cheb (m - n) x) ∧
      (∀ m, n + 1 ≤ m → 2 * cheb m x * cheb (n + 1) x = cheb (m + (n + 1)) x + cheb (m - (n + 1)) x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun m _ => ?_, fun m hm => ?_⟩
      · rw [show cheb 0 x = 1 from rfl, Nat.add_zero, Nat.sub_zero]; ring
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have h := two_x_cheb k x
        show 2 * cheb (k + 1) x * cheb 1 x = cheb (k + 1 + 1) x + cheb (k + 1 - 1) x
        rw [show cheb 1 x = x from rfl, show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k by omega]
        linarith
    | succ n ih =>
      refine ⟨ih.2, fun m hm => ?_⟩
      have h1 := ih.2 m (by omega)
      have h0 := ih.1 m (by omega)
      have hA := two_x_cheb (m + n) x
      have hB := two_x_cheb (m - (n + 2)) x
      have e1 : m + n + 2 = m + (n + 1 + 1) := by omega
      have e2 : m - (n + 2) + 1 = m - (n + 1) := by omega
      have e3 : m - (n + 2) + 2 = m - n := by omega
      have e4 : m + n + 1 = m + (n + 1) := by omega
      have e5 : m - (n + 2) = m - (n + 1 + 1) := by omega
      rw [e1, e4] at hA
      rw [e2, e3, e5] at hB
      rw [show cheb (n + 1 + 1) x = 2 * x * cheb (n + 1) x - cheb n x from rfl]
      linear_combination (2 * x) * h1 - h0 + hA + hB
  exact (key n).1 m h

def dist (a b : ℕ) : ℕ := if b ≤ a then a - b else b - a

theorem cheb_prod (x : ℝ) (a b : ℕ) : cheb a x * cheb b x = (cheb (a + b) x + cheb (dist a b) x) / 2 := by
  unfold dist
  split_ifs with h
  · linear_combination (cheb_mul x b a h) / 2
  · have h' := cheb_mul x a b (by omega)
    rw [Nat.add_comm b a] at h'
    linear_combination h' / 2

theorem cheb_abs_le (x : ℝ) (hx : |x| ≤ 1) : ∀ n, |cheb n x| ≤ 1 := by
  have key : ∀ n, ∃ θ, x = Real.cos θ ∧ cheb n x = Real.cos (n * θ) := by
    obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc 0 Real.pi, Real.cos θ = x := by
      have := Real.surjOn_cos (show x ∈ Set.Icc (-1) 1 from ⟨by linarith [abs_le.mp hx], (abs_le.mp hx).2⟩)
      obtain ⟨θ, hθ, h⟩ := this; exact ⟨θ, hθ, h⟩
    intro n
    refine ⟨θ, hθ.symm, ?_⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [cheb]
      | 1, _ => simp [cheb, hθ]
      | n + 2, ih =>
        rw [cheb_succ_succ, ih (n + 1) (by omega), ih n (by omega), ← hθ]
        have := Real.cos_add ((n + 1 : ℝ) * θ) θ
        have h2 := Real.cos_sub ((n + 1 : ℝ) * θ) θ
        push_cast
        rw [show ((n : ℝ) + 2) * θ = (n + 1) * θ + θ by ring, show (n : ℝ) * θ = (n + 1) * θ - θ by ring]
        rw [this, h2]; ring
  intro n
  obtain ⟨θ, -, h⟩ := key n
  rw [h]; exact Real.abs_cos_le_one _

/-! ## One-variable series -/

abbrev CS1 := List (ℕ × ℚ)

noncomputable def ev1 (c : CS1) (x : ℝ) : ℝ := (c.map (fun e => (e.2 : ℝ) * cheb e.1 x)).sum

def mul1 (a b : CS1) : CS1 :=
  a.flatMap (fun e => b.flatMap (fun f => [(e.1 + f.1, e.2 * f.2 / 2), (dist e.1 f.1, e.2 * f.2 / 2)]))

theorem sum_flatMap' {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem sum_map_mul_r {α : Type*} (l : List α) (f : α → ℝ) (r : ℝ) :
    (l.map (fun a => f a * r)).sum = (l.map f).sum * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_mul_l {α : Type*} (l : List α) (f : α → ℝ) (r : ℝ) :
    (l.map (fun a => r * f a)).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_congr {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem ev1_mul (a b : CS1) (x : ℝ) : ev1 (mul1 a b) x = ev1 a x * ev1 b x := by
  unfold ev1 mul1
  rw [List.map_flatMap, sum_flatMap', ← sum_map_mul_r]
  apply sum_map_congr; intro e _
  rw [List.map_flatMap, sum_flatMap', ← sum_map_mul_l]
  apply sum_map_congr; intro f _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show (e.2 : ℝ) * cheb e.1 x * ((f.2 : ℝ) * cheb f.1 x) = (e.2 : ℝ) * f.2 * (cheb e.1 x * cheb f.1 x) by ring,
    cheb_prod]
  push_cast; ring

def sc1 (w : ℚ) (c : CS1) : CS1 := c.map (fun e => (e.1, w * e.2))

theorem ev1_sc (w : ℚ) (c : CS1) (x : ℝ) : ev1 (sc1 w c) x = w * ev1 c x := by
  unfold ev1 sc1
  rw [List.map_map, ← sum_map_mul_l]
  apply sum_map_congr; intro e _
  simp only [Function.comp]; push_cast; ring

theorem ev1_append (a b : CS1) (x : ℝ) : ev1 (a ++ b) x = ev1 a x + ev1 b x := by
  unfold ev1; rw [List.map_append, List.sum_append]

/-! ## Three-variable series -/

abbrev K3 := ℕ × ℕ × ℕ
abbrev CS3 := List (K3 × ℚ)

noncomputable def m3 (k : K3) (x y z : ℝ) : ℝ := cheb k.1 x * cheb k.2.1 y * cheb k.2.2 z

noncomputable def ev3 (c : CS3) (x y z : ℝ) : ℝ := (c.map (fun e => (e.2 : ℝ) * m3 e.1 x y z)).sum

def pr3 (k l : K3) (q : ℚ) : CS3 :=
  [((k.1 + l.1, k.2.1 + l.2.1, k.2.2 + l.2.2), q), ((k.1 + l.1, k.2.1 + l.2.1, dist k.2.2 l.2.2), q),
   ((k.1 + l.1, dist k.2.1 l.2.1, k.2.2 + l.2.2), q), ((k.1 + l.1, dist k.2.1 l.2.1, dist k.2.2 l.2.2), q),
   ((dist k.1 l.1, k.2.1 + l.2.1, k.2.2 + l.2.2), q), ((dist k.1 l.1, k.2.1 + l.2.1, dist k.2.2 l.2.2), q),
   ((dist k.1 l.1, dist k.2.1 l.2.1, k.2.2 + l.2.2), q), ((dist k.1 l.1, dist k.2.1 l.2.1, dist k.2.2 l.2.2), q)]

def mul3 (a b : CS3) : CS3 := a.flatMap (fun e => b.flatMap (fun f => pr3 e.1 f.1 (e.2 * f.2 / 8)))

theorem ev3_pr3 (k l : K3) (q : ℚ) (x y z : ℝ) :
    ev3 (pr3 k l q) x y z = 8 * q * (m3 k x y z * m3 l x y z) := by
  have e : m3 k x y z * m3 l x y z = (cheb k.1 x * cheb l.1 x) * (cheb k.2.1 y * cheb l.2.1 y) *
      (cheb k.2.2 z * cheb l.2.2 z) := by unfold m3; ring
  rw [e, cheb_prod x k.1 l.1, cheb_prod y k.2.1 l.2.1, cheb_prod z k.2.2 l.2.2]
  simp only [ev3, pr3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem ev3_mul (a b : CS3) (x y z : ℝ) : ev3 (mul3 a b) x y z = ev3 a x y z * ev3 b x y z := by
  have hpr : ∀ (k l : K3) (q : ℚ), ((pr3 k l q).map (fun e => (e.2 : ℝ) * m3 e.1 x y z)).sum =
      8 * q * (m3 k x y z * m3 l x y z) := fun k l q => ev3_pr3 k l q x y z
  unfold ev3 mul3
  rw [List.map_flatMap, sum_flatMap', ← sum_map_mul_r]
  apply sum_map_congr; intro e _
  rw [List.map_flatMap, sum_flatMap', ← sum_map_mul_l]
  apply sum_map_congr; intro f _
  rw [hpr]
  push_cast; ring

def sc3 (w : ℚ) (c : CS3) : CS3 := c.map (fun e => (e.1, w * e.2))

theorem ev3_sc (w : ℚ) (c : CS3) (x y z : ℝ) : ev3 (sc3 w c) x y z = w * ev3 c x y z := by
  unfold ev3 sc3
  rw [List.map_map, ← sum_map_mul_l]
  apply sum_map_congr; intro e _
  simp only [Function.comp]; push_cast; ring

theorem ev3_append (a b : CS3) (x y z : ℝ) : ev3 (a ++ b) x y z = ev3 a x y z + ev3 b x y z := by
  unfold ev3; rw [List.map_append, List.sum_append]

/-- A linear combination of series. -/
def lin3 (ts : List (ℚ × CS3)) : CS3 := ts.flatMap (fun t => sc3 t.1 t.2)

theorem ev3_lin3 (ts : List (ℚ × CS3)) (x y z : ℝ) :
    ev3 (lin3 ts) x y z = (ts.map (fun t => (t.1 : ℝ) * ev3 t.2 x y z)).sum := by
  induction ts with
  | nil => simp [lin3, ev3]
  | cons t ts ih =>
    simp only [lin3, List.flatMap_cons] at ih ⊢
    rw [ev3_append, ev3_sc, ih, List.map_cons, List.sum_cons]

def one3 : CS3 := [((0, 0, 0), 1)]
def mono3 (k : K3) : CS3 := [(k, 1)]

theorem ev3_one (x y z : ℝ) : ev3 one3 x y z = 1 := by simp [ev3, one3, m3, cheb]
theorem ev3_mono (k : K3) (x y z : ℝ) : ev3 (mono3 k) x y z = m3 k x y z := by simp [ev3, mono3]

/-! ## Averaged outer products are positive semidefinite -/

theorem list_sum_double {β : Type*} (L : List β) (F : β → ℕ → ℕ → ℝ) (m : ℕ) :
    (L.map (fun g => ∑ i ∈ range m, ∑ j ∈ range m, F g i j)).sum =
      ∑ i ∈ range m, ∑ j ∈ range m, (L.map (fun g => F g i j)).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]

/-- Groups of samples sharing one feature vector; each group's total weight is nonnegative. -/
theorem psd_groups {α β : Type*} (G : List (β × List α)) (w : α → ℝ) (φ : ℕ → β → ℝ) (n : ℕ)
    (M : ℕ → ℕ → ℝ) (hw : ∀ g ∈ G, 0 ≤ (g.2.map w).sum)
    (hM : ∀ i < n, ∀ j < n, M i j = (G.map (fun g => (g.2.map w).sum * φ i g.1 * φ j g.1)).sum) :
    PSDn M n := by
  intro v
  have e : ∑ i ∈ range n, ∑ j ∈ range n, v i * M i j * v j =
      (G.map (fun g => (g.2.map w).sum * (∑ i ∈ range n, v i * φ i g.1) ^ 2)).sum := by
    have h1 : ∀ g : β × List α, (g.2.map w).sum * (∑ i ∈ range n, v i * φ i g.1) ^ 2 =
        ∑ i ∈ range n, ∑ j ∈ range n, v i * ((g.2.map w).sum * φ i g.1 * φ j g.1) * v j := by
      intro g
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [List.map_congr_left (fun g _ => h1 g)]
    rw [list_sum_double G (fun g i j => v i * ((g.2.map w).sum * φ i g.1 * φ j g.1) * v j)]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    rw [hM i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
    rw [← sum_map_mul_l, ← sum_map_mul_r]
  rw [e]
  apply List.sum_nonneg
  intro t ht
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
  exact mul_nonneg (hw g hg) (sq_nonneg _)

/-- Ungrouped form: nonnegative weights. -/
theorem psd_avg {α : Type*} (S : List α) (w : α → ℝ) (φ : ℕ → α → ℝ) (n : ℕ) (M : ℕ → ℕ → ℝ)
    (hw : ∀ s ∈ S, 0 ≤ w s) (hM : ∀ i < n, ∀ j < n, M i j = (S.map (fun s => w s * φ i s * φ j s)).sum) :
    PSDn M n := by
  apply psd_groups (S.map (fun s => (s, [s]))) w φ n M
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
    simpa using hw s hs
  · intro i hi j hj
    rw [hM i hi j hj, List.map_map]
    apply sum_map_congr; intro s _
    simp

end Thomson.Sem

/-! # Semantic layer, part 2: sparse lists with any keys, sorted merging, moment operators

Claude, 2026-12-11. (Appended to SemCheb.) `lsum f c = Σ_e c_e f(key_e)` covers rows (`rval`, keys are
columns), one-variable series (`ev1`) and three-variable series (`ev3`). Sorted merging in a balanced tree
keeps every value; `entryRow` recomputes a block entry from its parts (coefficient, moment type, two basis
monomials, a weight series) exactly as the generator does. -/

namespace Thomson.Sem
open Finset
open Thomson.DualCert (Row rval PSDn)

noncomputable def lsum {κ : Type*} (f : κ → ℝ) (c : List (κ × ℚ)) : ℝ := (c.map (fun e => (e.2 : ℝ) * f e.1)).sum

theorem lsum_nil {κ : Type*} (f : κ → ℝ) : lsum f [] = 0 := rfl
theorem lsum_cons {κ : Type*} (f : κ → ℝ) (e : κ × ℚ) (c : List (κ × ℚ)) :
    lsum f (e :: c) = e.2 * f e.1 + lsum f c := by simp [lsum]
theorem lsum_append {κ : Type*} (f : κ → ℝ) (a b : List (κ × ℚ)) : lsum f (a ++ b) = lsum f a + lsum f b := by
  simp [lsum, List.map_append, List.sum_append]

theorem rval_eq (r : Row) (x : ℕ → ℝ) : rval r x = lsum x r := rfl
theorem ev1_eq (c : CS1) (x : ℝ) : ev1 c x = lsum (fun n => cheb n x) c := rfl
theorem ev3_eq (c : CS3) (x y z : ℝ) : ev3 c x y z = lsum (fun k => m3 k x y z) c := rfl

def insG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (c : κ) (v : ℚ) : List (κ × ℚ) → List (κ × ℚ)
  | [] => [(c, v)]
  | (c', v') :: rest =>
      if c = c' then (c', v + v') :: rest
      else if lt c c' then (c, v) :: (c', v') :: rest else (c', v') :: insG lt c v rest

theorem lsum_insG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (f : κ → ℝ) (c : κ) (v : ℚ) :
    ∀ r : List (κ × ℚ), lsum f (insG lt c v r) = v * f c + lsum f r := by
  intro r
  induction r with
  | nil => simp [insG, lsum]
  | cons e rest ih =>
    obtain ⟨c', v'⟩ := e
    by_cases h1 : c = c'
    · subst h1
      have e : insG lt c v ((c, v') :: rest) = (c, v + v') :: rest := by simp [insG]
      rw [e, lsum_cons, lsum_cons]; push_cast; ring
    · by_cases h2 : lt c c' = true
      · have e : insG lt c v ((c', v') :: rest) = (c, v) :: (c', v') :: rest := by simp [insG, h1, h2]
        rw [e, lsum_cons]
      · have e : insG lt c v ((c', v') :: rest) = (c', v') :: insG lt c v rest := by simp [insG, h1, h2]
        rw [e, lsum_cons, lsum_cons, ih]; ring

def mergeG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (a b : List (κ × ℚ)) : List (κ × ℚ) :=
  a.foldr (fun e acc => insG lt e.1 e.2 acc) b

theorem lsum_mergeG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (f : κ → ℝ) :
    ∀ (a b : List (κ × ℚ)), lsum f (mergeG lt a b) = lsum f a + lsum f b := by
  intro a
  induction a with
  | nil => intro b; simp [mergeG, lsum]
  | cons e a ih =>
    intro b
    simp only [mergeG, List.foldr_cons] at ih ⊢
    rw [lsum_insG, ih, lsum_cons]; ring

/-- Sorting merge in a balanced tree (bounded recursion depth in the kernel). -/
def normG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) : ℕ → List (κ × ℚ) → List (κ × ℚ)
  | 0, r => mergeG lt r []
  | d + 1, r => if r.length ≤ 64 then mergeG lt r []
      else mergeG lt (normG lt d (r.take (r.length / 2))) (normG lt d (r.drop (r.length / 2)))

theorem lsum_normG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (f : κ → ℝ) :
    ∀ (d : ℕ) (r : List (κ × ℚ)), lsum f (normG lt d r) = lsum f r := by
  intro d
  induction d with
  | zero => intro r; show lsum f (mergeG lt r []) = lsum f r; rw [lsum_mergeG, lsum_nil, add_zero]
  | succ d ih =>
    intro r
    simp only [normG]
    split_ifs
    · rw [lsum_mergeG, lsum_nil, add_zero]
    · rw [lsum_mergeG, ih, ih, ← lsum_append, List.take_append_drop]

def nzG {κ : Type*} (c : List (κ × ℚ)) : List (κ × ℚ) := c.filter (fun e => e.2 != 0)

theorem lsum_nzG {κ : Type*} (f : κ → ℝ) : ∀ c : List (κ × ℚ), lsum f (nzG c) = lsum f c := by
  intro c
  induction c with
  | nil => rfl
  | cons e c ih =>
    unfold nzG at ih ⊢
    by_cases h : e.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, lsum_cons, h]; simp
    · rw [List.filter_cons_of_pos (by simp [h]), lsum_cons, lsum_cons, ih]

def ltN (a b : ℕ) : Bool := decide (a < b)
def lt3 (a b : K3) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 < b.2.2))))

/-- Normalised row (sorted columns, no zero coefficients). -/
def nrmR (r : Row) : Row := nzG (normG ltN 14 r)
def nrm1 (c : CS1) : CS1 := nzG (normG ltN 12 c)
def nrm3 (c : CS3) : CS3 := nzG (normG lt3 12 c)

theorem rval_nrmR (r : Row) (x : ℕ → ℝ) : rval (nrmR r) x = rval r x := by
  rw [rval_eq, rval_eq, nrmR, lsum_nzG, lsum_normG]
theorem ev1_nrm1 (c : CS1) (x : ℝ) : ev1 (nrm1 c) x = ev1 c x := by
  rw [ev1_eq, ev1_eq, nrm1, lsum_nzG, lsum_normG]
theorem ev3_nrm3 (c : CS3) (x y z : ℝ) : ev3 (nrm3 c) x y z = ev3 c x y z := by
  rw [ev3_eq, ev3_eq, nrm3, lsum_nzG, lsum_normG]

def rsc (w : ℚ) (r : Row) : Row := r.map (fun e => (e.1, w * e.2))

theorem rval_rsc (w : ℚ) (r : Row) (x : ℕ → ℝ) : rval (rsc w r) x = w * rval r x := by
  unfold rval rsc
  rw [List.map_map, ← sum_map_mul_l]
  apply sum_map_congr; intro e _
  simp only [Function.comp]; push_cast; ring

def rlin (ts : List (ℚ × Row)) : Row := ts.flatMap (fun t => rsc t.1 t.2)

theorem rval_rlin (ts : List (ℚ × Row)) (x : ℕ → ℝ) :
    rval (rlin ts) x = (ts.map (fun t => (t.1 : ℝ) * rval t.2 x)).sum := by
  induction ts with
  | nil => simp [rlin, rval]
  | cons t ts ih =>
    simp only [rlin, List.flatMap_cons] at ih ⊢
    rw [rval_eq, lsum_append, ← rval_eq, ← rval_eq, rval_rsc, ih, List.map_cons, List.sum_cons]

def relabel (cols : List ℕ) (r : Row) : Row := r.map (fun e => (cols.getD e.1 0, e.2))

theorem rval_relabel (cols : List ℕ) (r : Row) (x : ℕ → ℝ) :
    rval (relabel cols r) x = rval r (fun k => x (cols.getD k 0)) := by
  unfold rval relabel; rw [List.map_map]; rfl

/-! ## Averages -/

noncomputable def avg {α : Type*} (S : List α) (f : α → ℝ) : ℝ := (S.map f).sum / S.length

theorem avg_add {α : Type*} (S : List α) (f g : α → ℝ) :
    avg S (fun s => f s + g s) = avg S f + avg S g := by
  unfold avg; rw [← add_div]; congr 1
  induction S with
  | nil => simp
  | cons s S ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem avg_mul {α : Type*} (S : List α) (w : ℝ) (f : α → ℝ) : avg S (fun s => w * f s) = w * avg S f := by
  unfold avg; rw [sum_map_mul_l, mul_div_assoc]

theorem avg_zero {α : Type*} (S : List α) : avg S (fun _ => (0 : ℝ)) = 0 := by
  unfold avg; simp

theorem avg_congr {α : Type*} (S : List α) (f g : α → ℝ) (h : ∀ s ∈ S, f s = g s) : avg S f = avg S g := by
  unfold avg; rw [List.map_congr_left h]

/-- `Σ_e c_e · avg(ω · T_{key_e}) = avg(ω · ev3 c)`. -/
theorem avg_lsum {α : Type*} (S : List α) (ω : α → ℝ) (crd : α → ℝ × ℝ × ℝ) (c : CS3) :
    (c.map (fun e => (e.2 : ℝ) * avg S (fun s => ω s * m3 e.1 (crd s).1 (crd s).2.1 (crd s).2.2))).sum =
      avg S (fun s => ω s * ev3 c (crd s).1 (crd s).2.1 (crd s).2.2) := by
  induction c with
  | nil => simp [ev3, avg_zero]
  | cons e c ih =>
    have h : (fun s => ω s * ev3 (e :: c) (crd s).1 (crd s).2.1 (crd s).2.2) =
        (fun s => (e.2 : ℝ) * (ω s * m3 e.1 (crd s).1 (crd s).2.1 (crd s).2.2) +
          ω s * ev3 c (crd s).1 (crd s).2.1 (crd s).2.2) := by
      funext s; simp only [ev3, List.map_cons, List.sum_cons]; ring
    rw [h, avg_add, avg_mul, ← ih, List.map_cons, List.sum_cons]

/-! ## Moment operators and parts -/

/-- `Σ_e c_e · mom(key_e)`, unnormalised. -/
def opR (mom : K3 → Row) (c : CS3) : Row := rlin (c.map (fun e => (e.2, mom e.1)))

theorem rval_opR (mom : K3 → Row) (c : CS3) (x : ℕ → ℝ) :
    rval (opR mom c) x = (c.map (fun e => (e.2 : ℝ) * rval (mom e.1) x)).sum := by
  induction c with
  | nil => simp [opR, rlin, rval]
  | cons e c ih =>
    simp only [opR, rlin, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [rval_eq, lsum_append, ← rval_eq, ← rval_eq, rval_rsc, ih, List.sum_cons]

/-- One part of a block entry: `c · oper_g(T_{k1} T_{k2} W_w)`. -/
structure Part where
  c : ℚ
  g : ℕ
  k1 : K3
  k2 : K3
  w : ℕ

def partE (W : List CS3) (p : Part) : CS3 := nrm3 (mul3 (nrm3 (mul3 (mono3 p.k1) (mono3 p.k2))) (W.getD p.w []))

def entryRow (mom : ℕ → K3 → Row) (W : List CS3) (ps : List Part) : Row :=
  nrmR (rlin (ps.map (fun p => (p.c, opR (mom p.g) (partE W p)))))

def partsOK (supp : ℕ → K3 → Bool) (W : List CS3) (ps : List Part) : Bool :=
  ps.all (fun p => (partE W p).all (fun e => supp p.g e.1))

/-- Moment semantics of an instance: types `g` with samples `S g`, sample weights `ω g`, coordinates `crd g`. -/
def MomSem {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (x : ℕ → ℝ) : Prop :=
  ∀ g k, supp g k = true →
    rval (mom g k) x = avg (S g) (fun s => ω g s * m3 k (crd g s).1 (crd g s).2.1 (crd g s).2.2)

/-- Value of a part under the moment semantics. -/
noncomputable def partVal {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (W : List CS3) (p : Part) : ℝ :=
  p.c * avg (S p.g) (fun s => ω p.g s * ev3 (W.getD p.w []) (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2 *
    m3 p.k1 (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2 * m3 p.k2 (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2)

theorem ev3_partE (W : List CS3) (p : Part) (x y z : ℝ) :
    ev3 (partE W p) x y z = ev3 (W.getD p.w []) x y z * m3 p.k1 x y z * m3 p.k2 x y z := by
  rw [partE, ev3_nrm3, ev3_mul, ev3_nrm3, ev3_mul, ev3_mono, ev3_mono]; ring

theorem opR_val {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (x : ℕ → ℝ) (hm : MomSem S ω crd mom supp x)
    (g : ℕ) (c : CS3) (hs : ∀ e ∈ c, supp g e.1 = true) :
    rval (opR (mom g) c) x = avg (S g) (fun s => ω g s * ev3 c (crd g s).1 (crd g s).2.1 (crd g s).2.2) := by
  rw [rval_opR, ← avg_lsum]
  apply sum_map_congr; intro e he
  rw [hm g e.1 (hs e he)]

theorem part_val {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (x : ℕ → ℝ) (hm : MomSem S ω crd mom supp x)
    (W : List CS3) (p : Part) (hs : ∀ e ∈ partE W p, supp p.g e.1 = true) :
    (p.c : ℝ) * rval (opR (mom p.g) (partE W p)) x = partVal S ω crd W p := by
  rw [opR_val S ω crd mom supp x hm p.g (partE W p) hs]
  unfold partVal
  have : ∀ s, ω p.g s * ev3 (partE W p) (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2 =
      ω p.g s * ev3 (W.getD p.w []) (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2 *
        m3 p.k1 (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2 * m3 p.k2 (crd p.g s).1 (crd p.g s).2.1 (crd p.g s).2.2 := by
    intro s; rw [ev3_partE]; ring
  simp only [this]

theorem rval_entryRow {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (x : ℕ → ℝ) (hm : MomSem S ω crd mom supp x)
    (W : List CS3) (ps : List Part) (hok : partsOK supp W ps = true) :
    rval (entryRow mom W ps) x = (ps.map (fun p => partVal S ω crd W p)).sum := by
  unfold entryRow
  rw [rval_nrmR, rval_rlin, List.map_map]
  apply sum_map_congr; intro p hp
  dsimp only [Function.comp_apply]
  have hs : ∀ e ∈ partE W p, supp p.g e.1 = true := by
    have := List.all_eq_true.mp hok p hp
    exact List.all_eq_true.mp this
  exact part_val S ω crd mom supp x hm W p hs

end Thomson.Sem

/-! # Semantic layer, part 3: blocks tied to their parts by a kernel check; PSD forms

Claude, 2026-12-11. A data block (local rows + `cols`) is tied to a specification (`BSpec`: the parts of
every entry) by a Boolean kernel check. The theorems turn the check plus the moment semantics of an
instance into the value of every entry and, for single-part ("local") blocks with nonnegative sample
weights, into positive semidefiniteness of the block matrix (unpacked symmetric convention). -/

namespace Thomson.Sem
open Finset
open Thomson.DualCert (Row rval PSDn)

def rowAt (rows : List (List Row)) (i j : ℕ) : Row := (rows.getD j []).getD i []

/-- The symmetric matrix of a block evaluated at `x` (local column `k` is global column `cols[k]`). -/
noncomputable def matOf (rows : List (List Row)) (cols : List ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then rval (rowAt rows i j) (fun k => x (cols.getD k 0))
  else rval (rowAt rows j i) (fun k => x (cols.getD k 0))

theorem avg_eq_sum {α : Type*} (S : List α) (f : α → ℝ) :
    avg S f = (S.map (fun s => f s / S.length)).sum := by
  unfold avg
  have : ∀ (l : List α), (l.map (fun s => f s / S.length)).sum = (l.map f).sum / S.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [this]

theorem matOf_psd {α : Type*} (rows : List (List Row)) (cols : List ℕ) (x : ℕ → ℝ) (n : ℕ)
    (S : List α) (w : α → ℝ) (φ : ℕ → α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (he : ∀ i j, i ≤ j → j < n → rval (rowAt rows i j) (fun k => x (cols.getD k 0)) =
      avg S (fun s => w s * φ i s * φ j s)) :
    PSDn (matOf rows cols x) n := by
  apply Thomson.Sem.psd_avg S (fun s => w s / S.length) φ n
  · intro s hs; exact div_nonneg (hw s hs) (Nat.cast_nonneg _)
  · intro i hi j hj
    unfold matOf
    split_ifs with h
    · rw [he i j h hj, avg_eq_sum]; apply sum_map_congr; intro s _; ring
    · rw [he j i (by omega) hi, avg_eq_sum]; apply sum_map_congr; intro s _; ring

theorem matOf_psd_groups {α β : Type*} (rows : List (List Row)) (cols : List ℕ) (x : ℕ → ℝ) (n : ℕ)
    (G : List (β × List α)) (w : α → ℝ) (φ : ℕ → β → ℝ) (hw : ∀ g ∈ G, 0 ≤ (g.2.map w).sum)
    (he : ∀ i j, i ≤ j → j < n → rval (rowAt rows i j) (fun k => x (cols.getD k 0)) =
      (G.map (fun g => (g.2.map w).sum * φ i g.1 * φ j g.1)).sum) :
    PSDn (matOf rows cols x) n := by
  apply Thomson.Sem.psd_groups G w φ n
  · exact hw
  · intro i hi j hj
    unfold matOf
    split_ifs with h
    · rw [he i j h hj]
    · rw [he j i (by omega) hi]; apply sum_map_congr; intro g _; ring

/-- Block specification: the parts of each entry. -/
inductive BSpec
  | loc (g : ℕ) (basis : List K3) (w : ℕ)
  | gen (P : List (List (List Part)))

def BSpec.parts : BSpec → ℕ → ℕ → List Part
  | .loc g basis w, i, j => [⟨1, g, basis.getD i (0, 0, 0), basis.getD j (0, 0, 0), w⟩]
  | .gen P, i, j => (P.getD j []).getD i []

def blockOK (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (sp : BSpec) : Bool :=
  (List.range n).all (fun j => (List.range (j + 1)).all (fun i =>
    partsOK supp W (sp.parts i j) && relabel cols (rowAt rows i j) == entryRow mom W (sp.parts i j)))

theorem blockOK_entry {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (x : ℕ → ℝ) (hm : MomSem S ω crd mom supp x)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n : ℕ) (sp : BSpec)
    (hok : blockOK mom supp W cols rows n sp = true) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    rval (rowAt rows i j) (fun k => x (cols.getD k 0)) = ((sp.parts i j).map (fun p => partVal S ω crd W p)).sum := by
  unfold blockOK at hok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hs, he⟩ := hok j hj i (by omega)
  rw [← rval_relabel, he, rval_entryRow S ω crd mom supp x hm W _ hs]

theorem loc_psd {α : Type*} (S : ℕ → List α) (ω : ℕ → α → ℝ) (crd : ℕ → α → ℝ × ℝ × ℝ)
    (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (x : ℕ → ℝ) (hm : MomSem S ω crd mom supp x)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK mom supp W cols rows n (.loc g basis w) = true)
    (hw : ∀ s ∈ S g, 0 ≤ ω g s * ev3 (W.getD w []) (crd g s).1 (crd g s).2.1 (crd g s).2.2) :
    PSDn (matOf rows cols x) n := by
  apply matOf_psd rows cols x n (S g) (fun s => ω g s * ev3 (W.getD w []) (crd g s).1 (crd g s).2.1 (crd g s).2.2)
    (fun i s => m3 (basis.getD i (0, 0, 0)) (crd g s).1 (crd g s).2.1 (crd g s).2.2) hw
  intro i j hij hj
  rw [blockOK_entry S ω crd mom supp x hm W cols rows n _ hok hij hj]
  simp only [BSpec.parts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  push_cast
  rw [one_mul]

end Thomson.Sem

/-! # The star moment scheme: column numbering and moment rows (computable)

Claude, 2026-12-11. Chord types `g` (`C, O, s1, …, co, oo`) carry dot normalisation `x̂ = (x - c)/r` and
chord normalisation `ŝ = (d - wc)/wr`. Variables: `colT g a` = avg `T_a(ŝ)/d` (`a ≠ 1`), `colM g k` = mixed
pair moment of type `g`. Semantic types: `st < ng` are the chord types themselves (groups: marginal rows of
the spoke dots; pair types: mixed variables and the three marginals), `st = ng + g` is the chord pseudo-type
of `g` (rows `T_a(ŝ)/d`, with `T_1` eliminated through `ŝ/d = (1 - wc/d)/wr`). -/

namespace Thomson.Star
open Thomson.Sem
open Thomson.DualCert (Row rval PSDn)

structure Scheme where
  ng : ℕ
  D : ℕ
  A : ℕ
  maxd : ℕ
  h : ℕ
  cs : List (ℚ × ℚ × ℚ × ℚ)
  pa : List ℕ
  pb : List ℕ
  sy : List Bool
  isG : List Bool

def Scheme.BLK (s : Scheme) : ℕ := (s.A + 1) + s.D ^ 3
def Scheme.colT (s : Scheme) (g a : ℕ) : ℕ := 1 + g * s.BLK + a
def Scheme.colM (s : Scheme) (g : ℕ) (k : K3) : ℕ :=
  1 + g * s.BLK + (s.A + 1) + k.1 * s.D * s.D + k.2.1 * s.D + k.2.2
def Scheme.cst (s : Scheme) (g : ℕ) : ℚ × ℚ × ℚ × ℚ := s.cs.getD g (0, 1, 0, 1)

def Scheme.chordRow (s : Scheme) (g a : ℕ) : Row :=
  if a = 1 then nrmR [(0, 1 / (s.cst g).2.2.2), (s.colT g 0, -(s.cst g).2.2.1 / (s.cst g).2.2.2)]
  else [(s.colT g a, 1)]

/-- `x̂` as a series in `ŝ`: `x = 1 - d²/2`, `d = wc + wr ŝ`. -/
def Scheme.tbase (s : Scheme) (g : ℕ) : CS1 :=
  let c := (s.cst g).1; let r := (s.cst g).2.1; let wc := (s.cst g).2.2.1; let wr := (s.cst g).2.2.2
  [(0, (1 - c - wc * wc / 2 - wr * wr / 4) / r), (1, -wc * wr / r), (2, -wr * wr / (4 * r))]

/-- `(T_n(x̂), T_{n+1}(x̂))` as series in `ŝ`. -/
def Scheme.tpair (s : Scheme) (g : ℕ) : ℕ → CS1 × CS1
  | 0 => ([(0, 1)], s.tbase g)
  | n + 1 => ((s.tpair g n).2,
      nrm1 (mul1 (sc1 2 (s.tbase g)) (s.tpair g n).2 ++ sc1 (-1) (s.tpair g n).1))

/-- avg `T_t(x̂)` over the samples of chord type `g`, through the chord moments. -/
def Scheme.unimomRow (s : Scheme) (g t : ℕ) : Row :=
  if t = 0 then [(0, 1)]
  else nrmR (rlin ((nrm1 (mul1 [(0, (s.cst g).2.2.1), (1, (s.cst g).2.2.2)] (s.tpair g t).1)).map
    (fun e => (e.2, s.chordRow g e.1))))

def Scheme.mom (s : Scheme) (st : ℕ) (k : K3) : Row :=
  if s.ng ≤ st then s.chordRow (st - s.ng) k.1
  else if s.isG.getD st false then s.unimomRow st k.1
  else if k.1 + k.2.1 = 0 then s.unimomRow st k.2.2
  else if k.2.1 + k.2.2 = 0 then s.unimomRow (s.pa.getD st 0) k.1
  else if k.1 + k.2.2 = 0 then s.unimomRow (s.pb.getD st 0) k.2.1
  else [(s.colM st (if s.sy.getD st false && decide (k.2.1 < k.1) then (k.2.1, k.1, k.2.2) else k), 1)]

def Scheme.supp (s : Scheme) (st : ℕ) (k : K3) : Bool :=
  if 2 * s.ng ≤ st then false
  else if s.ng ≤ st then k.2.1 == 0 && k.2.2 == 0 && decide (k.1 ≤ s.A)
  else if s.isG.getD st false then k.2.1 == 0 && k.2.2 == 0 && decide (k.1 ≤ s.maxd)
  else if k.1 + k.2.1 = 0 then decide (k.2.2 ≤ s.maxd)
  else if k.2.1 + k.2.2 = 0 then decide (k.1 ≤ s.maxd)
  else if k.1 + k.2.2 = 0 then decide (k.2.1 ≤ s.maxd)
  else decide (k.1 + k.2.1 + k.2.2 ≤ 2 * s.h)

end Thomson.Star

/-! # The star instance, part 1: chord rows and marginal rows have their physical meaning

Claude, 2026-12-11. For a list of sample pairs of unit vectors, the chord moment rows of a scheme evaluate
to `avg T_a(ŝ)/d` (with `T_1` eliminated), and the marginal rows `unimomRow g t` evaluate to
`avg T_t(x̂)` with `x = a·b`, `d = √(2 - 2x)`, `ŝ = (d - wc)/wr`, `x̂ = (x - c)/r`. -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset
open Thomson.DualCert (Row rval PSDn)

abbrev V3 := Fin 3 → ℝ

noncomputable def dot3 (a b : V3) : ℝ := ∑ i, a i * b i
noncomputable def chd (a b : V3) : ℝ := Real.sqrt (2 - 2 * dot3 a b)
noncomputable def nx (sc : Scheme) (g : ℕ) (t : ℝ) : ℝ := (t - (sc.cst g).1) / (sc.cst g).2.1
noncomputable def sh (sc : Scheme) (g : ℕ) (a b : V3) : ℝ := (chd a b - (sc.cst g).2.2.1) / (sc.cst g).2.2.2

theorem chd_sq (a b : V3) (h : dot3 a b ≤ 1) : chd a b ^ 2 = 2 - 2 * dot3 a b :=
  Real.sq_sqrt (by linarith)

theorem chd_pos (a b : V3) (h : dot3 a b < 1) : 0 < chd a b := Real.sqrt_pos.mpr (by linarith)

theorem cheb_zero (x : ℝ) : cheb 0 x = 1 := rfl
theorem cheb_one (x : ℝ) : cheb 1 x = x := rfl
theorem cheb_two (x : ℝ) : cheb 2 x = 2 * x * x - 1 := by
  show 2 * x * cheb 1 x - cheb 0 x = _; rfl

/-- `ŝ` undoes to the chord. -/
theorem sh_chd (sc : Scheme) (g : ℕ) (hw : (sc.cst g).2.2.2 ≠ 0) (a b : V3) :
    (sc.cst g).2.2.1 + (sc.cst g).2.2.2 * sh sc g a b = chd a b := by
  unfold sh; field_simp; ring

theorem ev1_tbase (sc : Scheme) (g : ℕ) (hr : (sc.cst g).2.1 ≠ 0) (hw : (sc.cst g).2.2.2 ≠ 0)
    (a b : V3) (h : dot3 a b ≤ 1) :
    ev1 (sc.tbase g) (sh sc g a b) = nx sc g (dot3 a b) := by
  have hd := chd_sq a b h
  have hs := sh_chd sc g hw a b
  simp only [Scheme.tbase, ev1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one,
    cheb_two, nx]
  generalize sh sc g a b = z at hs ⊢
  generalize chd a b = d at hd hs
  generalize sc.cst g = q at hr hw hs ⊢
  obtain ⟨c, r, wc, wr⟩ := q
  simp only at hr hw hs ⊢
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  push_cast
  field_simp
  have hx : dot3 a b = 1 - d ^ 2 / 2 := by linarith
  rw [hx, ← hs]
  ring

theorem ev1_tpair (sc : Scheme) (g : ℕ) (z : ℝ) : ∀ n, ev1 (sc.tpair g n).1 z = cheb n (ev1 (sc.tbase g) z) ∧
    ev1 (sc.tpair g n).2 z = cheb (n + 1) (ev1 (sc.tbase g) z) := by
  intro n
  induction n with
  | zero => simp [Scheme.tpair, ev1, cheb_zero, cheb_one]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [Scheme.tpair]; exact ih.2
    · simp only [Scheme.tpair]
      rw [ev1_nrm1, ev1_append, ev1_mul, ev1_sc, ev1_sc, ih.1, ih.2]
      rw [show n + 1 + 1 = n + 2 by ring, cheb_succ_succ]
      push_cast; ring

/-- `Σ_e c_e avg(T_e(ŝ)/d) = avg(ev1 c (ŝ) / d)`. -/
theorem avg_ev1 {α : Type*} (L : List α) (sz dd : α → ℝ) (c : CS1) :
    (c.map (fun e => (e.2 : ℝ) * avg L (fun q => cheb e.1 (sz q) / dd q))).sum =
      avg L (fun q => ev1 c (sz q) / dd q) := by
  induction c with
  | nil => simp [ev1, avg_zero]
  | cons e c ih =>
    have h : (fun q => ev1 (e :: c) (sz q) / dd q) =
        (fun q => (e.2 : ℝ) * (cheb e.1 (sz q) / dd q) + ev1 c (sz q) / dd q) := by
      funext q; simp only [ev1, List.map_cons, List.sum_cons]; ring
    rw [h, avg_add, avg_mul, ← ih, List.map_cons, List.sum_cons]

theorem rval_rlin_map (sc : Scheme) (g : ℕ) (c : CS1) (x : ℕ → ℝ) :
    rval (rlin (c.map (fun e => (e.2, sc.chordRow g e.1)))) x =
      (c.map (fun e => (e.2 : ℝ) * rval (sc.chordRow g e.1) x)).sum := by
  rw [rval_rlin, List.map_map]; rfl

/-- Marginal rows (`t ≥ 1`). -/
theorem unimom_val (sc : Scheme) (g t : ℕ) (ht : t ≠ 0) (x : ℕ → ℝ) (L : List (V3 × V3))
    (hr : (sc.cst g).2.1 ≠ 0) (hw : (sc.cst g).2.2.2 ≠ 0)
    (hch : ∀ a ≤ sc.A, rval (sc.chordRow g a) x = avg L (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2))
    (hkeys : (nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sc.tpair g t).1)).all
      (fun e => decide (e.1 ≤ sc.A)) = true)
    (hq : ∀ q ∈ L, dot3 q.1 q.2 < 1) :
    rval (sc.unimomRow g t) x = avg L (fun q => cheb t (nx sc g (dot3 q.1 q.2))) := by
  unfold Scheme.unimomRow
  rw [if_neg ht, rval_nrmR, rval_rlin_map]
  have hk := List.all_eq_true.mp hkeys
  rw [sum_map_congr _ _ (fun e => (e.2 : ℝ) * avg L (fun q => cheb e.1 (sh sc g q.1 q.2) / chd q.1 q.2))
    (fun e he => by rw [hch e.1 (by simpa using hk e he)]), avg_ev1]
  apply avg_congr; intro q hqL
  have h1 := hq q hqL
  rw [ev1_nrm1, ev1_mul, (ev1_tpair sc g _ t).1, ev1_tbase sc g hr hw q.1 q.2 h1.le]
  have hd := chd_pos q.1 q.2 h1
  have e2 : ev1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sh sc g q.1 q.2) = chd q.1 q.2 := by
    rw [← sh_chd sc g hw q.1 q.2]; simp [ev1, cheb_zero, cheb_one]
  have hd' := hd.ne'
  rw [e2]; field_simp

end Thomson.StarInst

/-! # The star instance, part 3: weight series built from coordinates, and their values

Claude, 2026-12-11. The weight series of the data (`W`) are rebuilt symbolically from the coordinate
series `x = c + r T_1(x̂)` (kernel check `W[w] = built`), so that their value at the normalised
coordinates of a sample is the intended polynomial in the actual dots. -/

namespace Thomson.StarInst
open Thomson.Sem Thomson.Star Finset
open Thomson.DualCert (Row rval PSDn ext)

/-- The coordinate series `c_g + r_g T_1` in coordinate `idx` (0, 1, 2). -/
def crd3 (sc : Scheme) (g idx : ℕ) : CS3 :=
  [((0, 0, 0), (sc.cst g).1),
   ((if idx = 0 then (1, 0, 0) else if idx = 1 then (0, 1, 0) else (0, 0, 1)), (sc.cst g).2.1)]

def linN (ts : List (ℚ × CS3)) : CS3 := nrm3 (lin3 ts)
def mulN (a b : CS3) : CS3 := nrm3 (mul3 a b)

theorem ev3_linN (ts : List (ℚ × CS3)) (x y z : ℝ) :
    ev3 (linN ts) x y z = (ts.map (fun t => (t.1 : ℝ) * ev3 t.2 x y z)).sum := by
  rw [linN, ev3_nrm3, ev3_lin3]

theorem ev3_mulN (a b : CS3) (x y z : ℝ) : ev3 (mulN a b) x y z = ev3 a x y z * ev3 b x y z := by
  rw [mulN, ev3_nrm3, ev3_mul]

theorem ev3_crd3 (sc : Scheme) (g idx : ℕ) (hr : (sc.cst g).2.1 ≠ 0) (x y z t : ℝ)
    (h : (if idx = 0 then x else if idx = 1 then y else z) = nx sc g t) :
    ev3 (crd3 sc g idx) x y z = t := by
  have hr' : ((sc.cst g).2.1 : ℝ) ≠ 0 := by exact_mod_cast hr
  unfold crd3 nx at *
  by_cases h0 : idx = 0
  · subst h0; simp only [if_true] at h ⊢
    simp [ev3, m3, cheb_zero, cheb_one, h]; field_simp; ring
  · by_cases h1 : idx = 1
    · subst h1; simp only [if_neg h0, if_true] at h ⊢
      simp [ev3, m3, cheb_zero, cheb_one, h]; field_simp; ring
    · simp only [if_neg h0, if_neg h1] at h ⊢
      simp [ev3, m3, cheb_zero, cheb_one, h]; field_simp; ring

/-- Polynomials in the three pair coordinates `u, v, t` of a mixed type with groups `a, b`. -/
structure UVT where
  u : CS3
  v : CS3
  t : CS3

def uvt (sc : Scheme) (a b g : ℕ) : UVT := ⟨crd3 sc a 0, crd3 sc b 1, crd3 sc g 2⟩

def one' : CS3 := one3

namespace UVT
variable (X : UVT)
def uv : CS3 := mulN X.u X.v
def cc : CS3 := linN [(1, X.t), (-1, X.uv)]
def su : CS3 := linN [(1, one3), (-1, mulN X.u X.u)]
def sv : CS3 := linN [(1, one3), (-1, mulN X.v X.v)]
def zz : CS3 := mulN X.su X.sv
def det : CS3 := linN [(1, one3), (2, mulN X.uv X.t), (-1, mulN X.u X.u), (-1, mulN X.v X.v), (-1, mulN X.t X.t)]
def area : CS3 :=
  linN [(4, mulN (linN [(1, one3), (-1, X.u)]) (linN [(1, one3), (-1, X.v)])),
        (-1, mulN (linN [(1, one3), (-1, X.u), (-1, X.v), (1, X.t)]) (linN [(1, one3), (-1, X.u), (-1, X.v), (1, X.t)]))]
/-- BV kernels `q_0 = 1`, `q_1 = t - uv`, `q_{l+1} = 2(t - uv) q_l - (1-u²)(1-v²) q_{l-1}` (pairs). -/
def qpair (X : UVT) : ℕ → CS3 × CS3
  | 0 => (one3, X.cc)
  | n + 1 => ((qpair X n).2, linN [(2, mulN X.cc (qpair X n).2), (-1, mulN X.zz (qpair X n).1)])
def q (l : ℕ) : CS3 := (qpair X l).1
end UVT

/-- `(1 - x²)^l` in coordinate 0 of group `a`. -/
def dgp (sc : Scheme) (a : ℕ) : ℕ → CS3
  | 0 => one3
  | l + 1 => mulN (dgp sc a l) (linN [(1, one3), (-1, mulN (crd3 sc a 0) (crd3 sc a 0))])


/-- Face-height weight `det - c2 · area`. -/
def UVT.face (X : UVT) (c2 : ℚ) : CS3 := linN [(1, X.det), (-c2, X.area)]

/-- Convex-turn weight `(D·Q + e·|D|max) · (1 + σ T_1(û))`, `D = 1 + u - v - t`, `Q = Σ c_ij T_i(v̂) T_j(t̂)`. -/
def UVT.cvx (X : UVT) (cq : List ((ℕ × ℕ) × ℚ)) (e : ℚ) (σ : ℚ) : CS3 :=
  let D := linN [(1, one3), (1, X.u), (-1, X.v), (-1, X.t)]
  let Q := linN (cq.map (fun t => (t.2, mono3 (0, t.1.1, t.1.2))))
  let up := linN [(1, mulN D Q), (e, one3)]
  if σ = 0 then mulN up one3 else mulN up (linN [(1, one3), (σ, mono3 (1, 0, 0))])

def powN (x : CS3) : ℕ → CS3
  | 0 => one3
  | n + 1 => mulN (powN x n) x

/-- Angle polynomial `Σ val · ½(u^i v^j + u^j v^i) (t - uv)^m`. -/
def UVT.angle (X : UVT) (terms : List (ℕ × ℕ × ℕ × ℚ)) : CS3 :=
  linN (terms.map (fun t => (t.2.2.2, mulN (linN [(1/2, mulN (powN X.u t.1) (powN X.v t.2.1)),
    (1/2, mulN (powN X.u t.2.1) (powN X.v t.1))]) (powN X.cc t.2.2.1))))

/-! ## Values -/

noncomputable def qreal (U V T : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, T - U * V)
  | n + 1 => ((qreal U V T n).2, 2 * (T - U * V) * (qreal U V T n).2 - (1 - U ^ 2) * (1 - V ^ 2) * (qreal U V T n).1)

section values
variable (X : UVT) (x y z U V T : ℝ)
  (hu : ev3 X.u x y z = U) (hv : ev3 X.v x y z = V) (ht : ev3 X.t x y z = T)
include hu hv ht

theorem ev3_uv : ev3 X.uv x y z = U * V := by rw [UVT.uv, ev3_mulN, hu, hv]
theorem ev3_cc : ev3 X.cc x y z = T - U * V := by
  rw [UVT.cc, ev3_linN]; simp [ev3_uv X x y z U V T hu hv ht, ht] <;> ring
theorem ev3_zz : ev3 X.zz x y z = (1 - U ^ 2) * (1 - V ^ 2) := by
  rw [UVT.zz, ev3_mulN, UVT.su, UVT.sv, ev3_linN, ev3_linN]
  simp [ev3_mulN, hu, hv, ev3_one]; ring
theorem ev3_det : ev3 X.det x y z = 1 + 2 * U * V * T - U ^ 2 - V ^ 2 - T ^ 2 := by
  rw [UVT.det, ev3_linN]
  simp [ev3_mulN, ev3_uv X x y z U V T hu hv ht, hu, hv, ht, ev3_one]; ring
theorem ev3_area : ev3 X.area x y z = 4 * (1 - U) * (1 - V) - (1 - U - V + T) ^ 2 := by
  rw [UVT.area, ev3_linN]
  simp [ev3_mulN, ev3_linN, hu, hv, ht, ev3_one]; ring
theorem ev3_face (c2 : ℚ) : ev3 (X.face c2) x y z =
    (1 + 2 * U * V * T - U ^ 2 - V ^ 2 - T ^ 2) - c2 * (4 * (1 - U) * (1 - V) - (1 - U - V + T) ^ 2) := by
  rw [UVT.face, ev3_linN]
  simp [ev3_det X x y z U V T hu hv ht, ev3_area X x y z U V T hu hv ht]; ring
theorem ev3_qpair (l : ℕ) : ev3 (X.qpair l).1 x y z = (qreal U V T l).1 ∧ ev3 (X.qpair l).2 x y z = (qreal U V T l).2 := by
  induction l with
  | zero => exact ⟨by simp [UVT.qpair, qreal, ev3_one], by simp [UVT.qpair, qreal, ev3_cc X x y z U V T hu hv ht]⟩
  | succ l ih =>
    refine ⟨by simp only [UVT.qpair, qreal]; exact ih.2, ?_⟩
    simp only [UVT.qpair, qreal]
    rw [ev3_linN]
    simp [ev3_mulN, ev3_cc X x y z U V T hu hv ht, ev3_zz X x y z U V T hu hv ht, ih.1, ih.2]; ring
theorem ev3_powN (w : CS3) (W' : ℝ) (hw : ev3 w x y z = W') (n : ℕ) : ev3 (powN w n) x y z = W' ^ n := by
  induction n with
  | zero => simp [powN, ev3_one]
  | succ n ih => rw [powN, ev3_mulN, ih, hw, pow_succ]

theorem ev3_Qpoly (cq : List ((ℕ × ℕ) × ℚ)) :
    ev3 (linN (cq.map (fun t => (t.2, mono3 (0, t.1.1, t.1.2))))) x y z =
      (cq.map (fun t => (t.2 : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum := by
  rw [ev3_linN, List.map_map]
  apply sum_map_congr; intro t _
  simp only [Function.comp, ev3_mono, m3, cheb_zero]; ring

theorem ev3_cvx (cq : List ((ℕ × ℕ) × ℚ)) (e σ : ℚ) :
    ev3 (X.cvx cq e σ) x y z =
      ((1 + U - V - T) * (cq.map (fun t => (t.2 : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum + e) *
        (if σ = 0 then 1 else 1 + σ * x) := by
  have hD : ev3 (linN [(1, one3), (1, X.u), (-1, X.v), (-1, X.t)]) x y z = 1 + U - V - T := by
    rw [ev3_linN]; simp [hu, hv, ht, ev3_one]; ring
  have hQ := ev3_Qpoly X x y z U V T hu hv ht cq
  have hup : ev3 (linN [(1, mulN (linN [(1, one3), (1, X.u), (-1, X.v), (-1, X.t)])
      (linN (cq.map (fun t => (t.2, mono3 (0, t.1.1, t.1.2)))))), (e, one3)]) x y z =
      (1 + U - V - T) * (cq.map (fun t => (t.2 : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum + e := by
    rw [ev3_linN]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_mulN, hD, hQ, ev3_one]
    push_cast; ring
  unfold UVT.cvx
  simp only
  split_ifs with h
  · rw [ev3_mulN, hup, ev3_one]
  · rw [ev3_mulN, hup, ev3_linN]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_one, ev3_mono, m3, cheb_zero, cheb_one]
    push_cast; ring

theorem ev3_angle (terms : List (ℕ × ℕ × ℕ × ℚ)) :
    ev3 (X.angle terms) x y z = (terms.map (fun t => (t.2.2.2 : ℝ) *
      ((U ^ t.1 * V ^ t.2.1 + U ^ t.2.1 * V ^ t.1) / 2 * (T - U * V) ^ t.2.2.1))).sum := by
  unfold UVT.angle
  rw [ev3_linN, List.map_map]
  apply sum_map_congr; intro t _
  simp only [Function.comp]
  rw [ev3_mulN, ev3_linN, ev3_powN X x y z U V T hu hv ht X.cc (T - U * V) (ev3_cc X x y z U V T hu hv ht)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_mulN,
    ev3_powN X x y z U V T hu hv ht X.u U hu, ev3_powN X x y z U V T hu hv ht X.v V hv]
  push_cast; ring

end values

end Thomson.StarInst

/-! # The star instance, part 2 (degree 7): samples, the moment vector, moment semantics

Claude, 2026-12-11. A degree-7 star has a centre `P`, its link `c 0 … c 6` in cyclic order and three
outside sites `o 0, o 1, o 2`. Chord types (scheme order): `0 C` spokes to the link, `1 O` spokes to the
outside, `2..4 s1..s3` link pairs at cyclic offset `d` (both orientations), `5 co`, `6 oo`.
The moment vector `yv` is defined from these samples; `momsem7` proves that every moment row of the
scheme (`Scheme.mom`) evaluates to its average, given only that all sample dots are `< 1`. -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

structure Star7 where
  P : V3
  c : Fin 7 → V3
  o : Fin 3 → V3

def m7 (m : ℕ) : Fin 7 := ⟨m % 7, Nat.mod_lt _ (by norm_num)⟩

namespace Star7
variable (s : Star7)
def cy (m : ℕ) : V3 := s.c (m7 m)
def sC : List (V3 × V3) := (List.range 7).map (fun m => (s.P, s.cy m))
def sO : List (V3 × V3) := [(s.P, s.o 0), (s.P, s.o 1), (s.P, s.o 2)]
def sS (d : ℕ) : List (V3 × V3) :=
  (List.range 7).flatMap (fun m => [(s.cy m, s.cy (m + d)), (s.cy m, s.cy (m + 7 - d))])
def sCO : List (V3 × V3) := (List.range 7).flatMap (fun m => [(s.cy m, s.o 0), (s.cy m, s.o 1), (s.cy m, s.o 2)])
def sOO : List (V3 × V3) := [(s.o 0, s.o 1), (s.o 1, s.o 0), (s.o 0, s.o 2), (s.o 2, s.o 0), (s.o 1, s.o 2), (s.o 2, s.o 1)]
def samp (g : ℕ) : List (V3 × V3) :=
  if g = 0 then s.sC else if g = 1 then s.sO else if g = 2 then s.sS 1 else if g = 3 then s.sS 2
  else if g = 4 then s.sS 3 else if g = 5 then s.sCO else s.sOO
end Star7

theorem range7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl

/-! ## Combinatorics of the sample lists -/

section comb
variable (s : Star7) (f : ℝ → ℝ) (F : V3 → V3 → ℝ)

theorem unif_S1_1 : avg (s.sS 1) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S1_2 : avg (s.sS 1) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S1 : avg (s.sS 1) (fun q => F q.1 q.2) = avg (s.sS 1) (fun q => F q.2 q.1) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S2_1 : avg (s.sS 2) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S2_2 : avg (s.sS 2) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S2 : avg (s.sS 2) (fun q => F q.1 q.2) = avg (s.sS 2) (fun q => F q.2 q.1) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S3_1 : avg (s.sS 3) (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_S3_2 : avg (s.sS 3) (fun q => f (dot3 s.P q.2)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem sym_S3 : avg (s.sS 3) (fun q => F q.1 q.2) = avg (s.sS 3) (fun q => F q.2 q.1) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_CO_1 : avg s.sCO (fun q => f (dot3 s.P q.1)) = avg s.sC (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_CO_2 : avg s.sCO (fun q => f (dot3 s.P q.2)) = avg s.sO (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_OO_1 : avg s.sOO (fun q => f (dot3 s.P q.1)) = avg s.sO (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem unif_OO_2 : avg s.sOO (fun q => f (dot3 s.P q.2)) = avg s.sO (fun q => f (dot3 q.1 q.2)) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

theorem sym_OO : avg s.sOO (fun q => F q.1 q.2) = avg s.sOO (fun q => F q.2 q.1) := by
  simp only [avg, Star7.sS, Star7.sC, Star7.sO, Star7.sCO, Star7.sOO, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil, Star7.cy, m7]
  all_goals (try norm_num)
  all_goals ring

end comb


theorem samp_ne_nil (s : Star7) (g : ℕ) : s.samp g ≠ [] := by
  unfold Star7.samp
  split_ifs <;> simp [Star7.sC, Star7.sO, Star7.sS, Star7.sCO, Star7.sOO, range7]


/-! ## The moment vector -/

def paL : List ℕ := [0, 1, 0, 0, 0, 0, 1]
def pbL : List ℕ := [0, 1, 0, 0, 0, 1, 1]

noncomputable def crdG (sc : Scheme) (s : Star7) (g : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if g < 2 then (nx sc g (dot3 q.1 q.2), 0, 0)
  else (nx sc (paL.getD g 0) (dot3 s.P q.1), nx sc (pbL.getD g 0) (dot3 s.P q.2), nx sc g (dot3 q.1 q.2))

noncomputable def Sx (s : Star7) (st : ℕ) : List (V3 × V3) := s.samp (if st < 7 then st else st - 7)
noncomputable def Ox (st : ℕ) (q : V3 × V3) : ℝ := if st < 7 then 1 else 1 / chd q.1 q.2
noncomputable def Cx (sc : Scheme) (s : Star7) (st : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if st < 7 then crdG sc s st q else (sh sc (st - 7) q.1 q.2, 0, 0)

def dec (D n : ℕ) : K3 := (n / (D * D), n / D % D, n % D)

noncomputable def yv (sc : Scheme) (s : Star7) (j : ℕ) : ℝ :=
  if j / sc.BLK < 7 then
    (if j % sc.BLK ≤ sc.A then
      (if j % sc.BLK = 1 then 0 else
        avg (s.samp (j / sc.BLK)) (fun q => cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2) / chd q.1 q.2))
     else avg (s.samp (j / sc.BLK)) (fun q => m3 (dec sc.D (j % sc.BLK - (sc.A + 1)))
        (crdG sc s (j / sc.BLK) q).1 (crdG sc s (j / sc.BLK) q).2.1 (crdG sc s (j / sc.BLK) q).2.2))
  else 0

/-- Facts about the degree-7 scheme data (checked by `decide` on the data). -/
structure SC7 (sc : Scheme) : Prop where
  ng : sc.ng = 7
  isG : sc.isG = [true, true, false, false, false, false, false]
  pa : sc.pa = paL
  pb : sc.pb = pbL
  sy : sc.sy = [false, false, true, true, true, false, true]
  D : sc.D = 2 * sc.h + 1
  mA : sc.maxd ≤ sc.A
  pos : ∀ g < 7, (sc.cst g).2.1 ≠ 0 ∧ (sc.cst g).2.2.2 ≠ 0
  keys : ∀ g < 7, ∀ t ≤ sc.maxd, (nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)]
    (sc.tpair g t).1)).all (fun e => decide (e.1 ≤ sc.A)) = true

/-- Distinct sample points (all sample dots `< 1`). -/
def Good7 (s : Star7) : Prop := ∀ g < 7, ∀ q ∈ s.samp g, dot3 q.1 q.2 < 1

theorem dec_enc (D i j z : ℕ) (hi : i < D) (hj : j < D) (hz : z < D) :
    dec D (i * D * D + j * D + z) = (i, j, z) := by
  have hD : 0 < D := by omega
  unfold dec
  have e1 : i * D * D + j * D + z = (j * D + z) + i * (D * D) := by ring
  have hjz : j * D + z < D * D := by nlinarith
  have e2 : i * D * D + j * D + z = z + (j + i * D) * D := by ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (i * D * D + j * D + z) / (D * D) = i
    rw [e1, Nat.add_mul_div_right _ _ (Nat.mul_pos hD hD), Nat.div_eq_of_lt hjz, zero_add]
  · show (i * D * D + j * D + z) / D % D = j
    rw [e2, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hz, zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hj]
  · show (i * D * D + j * D + z) % D = z
    rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]

theorem ext_colT (sc : Scheme) (s : Star7) (g a : ℕ) (hg : g < 7) (ha : a ≤ sc.A) :
    ext (yv sc s) (sc.colT g a) =
      if a = 1 then 0 else avg (s.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have haB : a < sc.BLK := by unfold Scheme.BLK; omega
  have e : sc.colT g a = (a + g * sc.BLK) + 1 := by unfold Scheme.colT; ring
  rw [e]
  show yv sc s (a + g * sc.BLK) = _
  have h1 : (a + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt haB, zero_add]
  have h2 : (a + g * sc.BLK) % sc.BLK = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haB]
  unfold yv
  rw [h1, h2, if_pos hg, if_pos ha]

theorem ext_colM (sc : Scheme) (s : Star7) (g : ℕ) (k : K3) (hg : g < 7)
    (h1 : k.1 < sc.D) (h2 : k.2.1 < sc.D) (h3 : k.2.2 < sc.D) :
    ext (yv sc s) (sc.colM g k) =
      avg (s.samp g) (fun q => m3 k (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2) := by
  have hD : 0 < sc.D := by omega
  set idx := k.1 * sc.D * sc.D + k.2.1 * sc.D + k.2.2 with hidx
  have hidxlt : idx < sc.D ^ 3 := by
    have : k.2.1 * sc.D + k.2.2 < sc.D * sc.D := by nlinarith
    have : idx < (k.1 + 1) * (sc.D * sc.D) := by rw [hidx]; nlinarith
    calc idx < (k.1 + 1) * (sc.D * sc.D) := this
      _ ≤ sc.D * (sc.D * sc.D) := Nat.mul_le_mul_right _ (by omega)
      _ = sc.D ^ 3 := by ring
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have hrB : sc.A + 1 + idx < sc.BLK := by unfold Scheme.BLK; omega
  have e : sc.colM g k = ((sc.A + 1 + idx) + g * sc.BLK) + 1 := by unfold Scheme.colM; rw [hidx]; ring
  rw [e]
  show yv sc s ((sc.A + 1 + idx) + g * sc.BLK) = _
  have e1 : ((sc.A + 1 + idx) + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
  have e2 : ((sc.A + 1 + idx) + g * sc.BLK) % sc.BLK = sc.A + 1 + idx := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrB]
  unfold yv
  rw [e1, e2, if_pos hg, if_neg (by omega), show sc.A + 1 + idx - (sc.A + 1) = idx by omega, hidx,
    dec_enc sc.D k.1 k.2.1 k.2.2 h1 h2 h3]

theorem avg_const {α : Type*} (L : List α) (hL : L ≠ []) (c : ℝ) : avg L (fun _ => c) = c := by
  unfold avg
  have hl : (L.length : ℝ) ≠ 0 := by
    have : 0 < L.length := List.length_pos_iff.mpr hL
    exact_mod_cast this.ne'
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; field_simp

theorem chordRow_val (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (g a : ℕ) (hg : g < 7)
    (ha : a ≤ sc.A) :
    rval (sc.chordRow g a) (ext (yv sc s)) = avg (s.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  unfold Scheme.chordRow
  split_ifs with h1
  · subst h1
    rw [rval_nrmR]
    simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT sc s g 0 hg (by omega), if_neg (by norm_num)]
    have hw := (h8.pos g hg).2
    have hw' : ((sc.cst g).2.2.2 : ℝ) ≠ 0 := by exact_mod_cast hw
    have hx0 : ext (yv sc s) 0 = 1 := rfl
    rw [hx0]
    have hpt : ∀ q ∈ s.samp g, cheb 1 (sh sc g q.1 q.2) / chd q.1 q.2 =
        1 / (sc.cst g).2.2.2 + (-(sc.cst g).2.2.1 / (sc.cst g).2.2.2) * (cheb 0 (sh sc g q.1 q.2) / chd q.1 q.2) := by
      intro q hq
      have hd := (chd_pos q.1 q.2 (hs g hg q hq)).ne'
      rw [cheb_one, cheb_zero, sh]; field_simp; ring
    rw [avg_congr _ _ _ hpt, avg_add, avg_mul, avg_const _ (samp_ne_nil s g)]
    push_cast; ring
  · simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT sc s g a hg ha, if_neg h1]; push_cast; ring


/-! ## Marginal and symmetry facts by type -/

theorem samp_eq (s : Star7) (g : ℕ) :
    s.samp g = (if g = 0 then s.sC else if g = 1 then s.sO else if g = 2 then s.sS 1 else if g = 3 then s.sS 2
      else if g = 4 then s.sS 3 else if g = 5 then s.sCO else s.sOO) := rfl

theorem marg_u (s : Star7) (st : ℕ) (h2 : 2 ≤ st) (h8 : st < 7) (f : ℝ → ℝ) :
    avg (s.samp st) (fun q => f (dot3 s.P q.1)) = avg (s.samp (paL.getD st 0)) (fun q => f (dot3 q.1 q.2)) := by
  interval_cases st <;> simp only [samp_eq, paL] <;> norm_num
  · exact unif_S1_1 s f
  · exact unif_S2_1 s f
  · exact unif_S3_1 s f
  · exact unif_CO_1 s f
  · exact unif_OO_1 s f

theorem marg_v (s : Star7) (st : ℕ) (h2 : 2 ≤ st) (h8 : st < 7) (f : ℝ → ℝ) :
    avg (s.samp st) (fun q => f (dot3 s.P q.2)) = avg (s.samp (pbL.getD st 0)) (fun q => f (dot3 q.1 q.2)) := by
  interval_cases st <;> simp only [samp_eq, pbL] <;> norm_num
  · exact unif_S1_2 s f
  · exact unif_S2_2 s f
  · exact unif_S3_2 s f
  · exact unif_CO_2 s f
  · exact unif_OO_2 s f

theorem symm_samp (s : Star7) (st : ℕ) (h2 : 2 ≤ st) (h8 : st < 7) (hsy : st ≠ 5) (F : V3 → V3 → ℝ) :
    avg (s.samp st) (fun q => F q.1 q.2) = avg (s.samp st) (fun q => F q.2 q.1) := by
  interval_cases st <;> simp only [samp_eq] <;> norm_num
  · exact sym_S1 s F
  · exact sym_S2 s F
  · exact sym_S3 s F
  · exact absurd rfl hsy
  · exact sym_OO s F

theorem dot3_comm (a b : V3) : dot3 a b = dot3 b a := by
  unfold dot3; apply Finset.sum_congr rfl; intro i _; ring

/-! ## Moment semantics -/

theorem group_val (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (g t : ℕ) (hg : g < 7)
    (ht : t ≤ sc.maxd) :
    rval (sc.unimomRow g t) (ext (yv sc s)) = avg (s.samp g) (fun q => cheb t (nx sc g (dot3 q.1 q.2))) := by
  by_cases h0 : t = 0
  · subst h0
    simp only [Scheme.unimomRow, if_true, rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show ext (yv sc s) 0 = 1 from rfl]
    simp only [cheb_zero]
    rw [avg_const _ (samp_ne_nil s g)]; push_cast; ring
  · exact unimom_val sc g t h0 _ (s.samp g) (h8.pos g hg).1 (h8.pos g hg).2
      (fun a ha => chordRow_val sc h8 s hs g a hg ha) (h8.keys g hg t ht) (hs g hg)

theorem m3_swap (k : K3) (x y z : ℝ) : m3 (k.2.1, k.1, k.2.2) y x z = m3 k x y z := by
  unfold m3; ring

theorem momsem7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) :
    MomSem (Sx s) Ox (Cx sc s) sc.mom sc.supp (ext (yv sc s)) := by
  intro st k hk
  obtain ⟨k1, k2, k3⟩ := k
  unfold Scheme.supp at hk
  unfold Scheme.mom
  rw [h8.ng] at hk ⊢
  by_cases h16 : 2 * 7 ≤ st
  · simp [h16] at hk
  rw [if_neg h16] at hk
  by_cases h8' : 7 ≤ st
  · rw [if_pos h8'] at hk ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
    subst hk2; subst hk3
    have hg : st - 7 < 7 := by omega
    rw [chordRow_val sc h8 s hs (st - 7) k1 hg hk1]
    simp only [Sx, Ox, Cx, if_neg (show ¬ st < 7 by omega)]
    apply avg_congr; intro q _
    simp only [m3, cheb_zero]; ring
  · rw [if_neg h8'] at hk ⊢
    have hst : st < 7 := by omega
    simp only [Sx, Ox, Cx, if_pos hst]
    by_cases hG : st < 2
    · have hig : sc.isG.getD st false = true := by rw [h8.isG]; interval_cases st <;> rfl
      rw [if_pos hig] at hk ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
      subst hk2; subst hk3
      rw [group_val sc h8 s hs st k1 hst hk1]
      apply avg_congr; intro q _
      simp only [crdG, if_pos hG, m3, cheb_zero]; ring
    · have hig : sc.isG.getD st false = false := by rw [h8.isG]; interval_cases st <;> rfl
      rw [if_neg (by rw [hig]; decide)] at hk ⊢
      have hcr : ∀ q : V3 × V3, crdG sc s st q =
          (nx sc (paL.getD st 0) (dot3 s.P q.1), nx sc (pbL.getD st 0) (dot3 s.P q.2), nx sc st (dot3 q.1 q.2)) := by
        intro q; simp only [crdG, if_neg hG]
      simp only [hcr]
      have hpa : paL.getD st 0 < 7 := by interval_cases st <;> decide
      have hpb : pbL.getD st 0 < 7 := by interval_cases st <;> decide
      simp only at hk ⊢
      by_cases c1 : k1 + k2 = 0
      · rw [if_pos c1] at hk ⊢
        obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k2 = 0 := by omega
        rw [group_val sc h8 s hs st k3 hst (by simpa using hk)]
        apply avg_congr; intro q _
        simp only [m3, cheb_zero]; ring
      · rw [if_neg c1] at hk ⊢
        by_cases c2 : k2 + k3 = 0
        · rw [if_pos c2] at hk ⊢
          obtain ⟨rfl, rfl⟩ : k2 = 0 ∧ k3 = 0 := by omega
          rw [h8.pa, group_val sc h8 s hs _ k1 hpa (by simpa using hk),
            ← marg_u s st (by omega) hst (fun t => cheb k1 (nx sc (paL.getD st 0) t))]
          apply avg_congr; intro q _
          simp only [m3, cheb_zero]; ring
        · rw [if_neg c2] at hk ⊢
          by_cases c3 : k1 + k3 = 0
          · rw [if_pos c3] at hk ⊢
            obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k3 = 0 := by omega
            rw [h8.pb, group_val sc h8 s hs _ k2 hpb (by simpa using hk),
              ← marg_v s st (by omega) hst (fun t => cheb k2 (nx sc (pbL.getD st 0) t))]
            apply avg_congr; intro q _
            simp only [m3, cheb_zero]; ring
          · rw [if_neg c3] at hk ⊢
            have hdeg : k1 + k2 + k3 ≤ 2 * sc.h := by simpa using hk
            have hD := h8.D
            simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            push_cast; rw [one_mul]
            split_ifs with hsw
            · -- swapped key on a symmetric type
              rw [ext_colM sc s st _ hst (by simp; omega) (by simp; omega) (by simp; omega)]
              have hsy : st ≠ 5 := by
                intro h6; subst h6; rw [h8.sy] at hsw; simp at hsw
              have hpab : paL.getD st 0 = pbL.getD st 0 := by
                interval_cases st <;> first | rfl | exact absurd rfl hsy
              simp only [hcr]
              rw [symm_samp s st (by omega) hst hsy (fun a b => m3 (k2, k1, k3) (nx sc (paL.getD st 0) (dot3 s.P a))
                (nx sc (pbL.getD st 0) (dot3 s.P b)) (nx sc st (dot3 a b)))]
              apply avg_congr; intro q _
              simp only [one_mul]
              rw [← hpab, dot3_comm q.2 q.1]
              exact m3_swap (k1, k2, k3) _ _ _
            · rw [ext_colM sc s st _ hst (by simp; omega) (by simp; omega) (by simp; omega)]
              simp only [hcr]
              apply avg_congr; intro q _; ring

end Thomson.StarInst7

/-! # The star instance, part 4 (degree 7): positive semidefiniteness of the local block families

Claude, 2026-12-11. Chord, pair-law mass, face-height and convex-turn blocks: every block checked by
`blockOK` against a local specification is PSD at the moment vector `yv sc s`, given the sign of its
sample weights (chord: `|ŝ| ≤ 1`; mass: nothing; face height and convex turn: geometric weights). -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

theorem chord_psd7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ) (σ : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc (7 + g) basis w) = true) (hg : g < 7)
    (hW : W.getD w [] = [((0, 0, 0), 1), ((1, 0, 0), σ)]) (hσ : σ = 1 ∨ σ = -1)
    (hsh : ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply loc_psd (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W cols rows n (7 + g) basis w hok
  intro q hq
  have h1 : ¬ 7 + g < 7 := by omega
  have h2 : 7 + g - 7 = g := by omega
  simp only [Sx, Ox, Cx, if_neg h1, h2] at hq ⊢
  rw [hW]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  have hd := chd_pos q.1 q.2 (hs g hg q hq)
  have hb := abs_le.mp (hsh q hq)
  apply mul_nonneg (by positivity)
  rcases hσ with rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]

theorem mass_psd7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n g : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc g basis w) = true) (hg : g < 7)
    (hW : W.getD w [] = one3) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply loc_psd (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W cols rows n g basis w hok
  intro q _
  simp only [Ox, if_pos hg, hW, ev3_one]; norm_num

/-- Coordinates of a mixed sample evaluate back to the actual dots. -/
theorem ev3_uvt (sc : Scheme) (h8 : SC7 sc) (s : Star7) (g a b : ℕ) (hg2 : 2 ≤ g) (hg : g < 7)
    (ha : paL.getD g 0 = a) (hb : pbL.getD g 0 = b) (q : V3 × V3) :
    ev3 (uvt sc a b g).u (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2 = dot3 s.P q.1 ∧
    ev3 (uvt sc a b g).v (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2 = dot3 s.P q.2 ∧
    ev3 (uvt sc a b g).t (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2 = dot3 q.1 q.2 := by
  have hpa : paL.getD g 0 < 7 := by interval_cases g <;> decide
  have hpb : pbL.getD g 0 < 7 := by interval_cases g <;> decide
  have hc : crdG sc s g q = (nx sc (paL.getD g 0) (dot3 s.P q.1), nx sc (pbL.getD g 0) (dot3 s.P q.2),
      nx sc g (dot3 q.1 q.2)) := by simp only [crdG, if_neg (show ¬ g < 2 by omega)]
  rw [hc]
  subst ha; subst hb
  refine ⟨?_, ?_, ?_⟩
  · exact ev3_crd3 sc _ 0 (h8.pos _ hpa).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc _ 1 (h8.pos _ hpb).1 _ _ _ _ (by simp)
  · exact ev3_crd3 sc _ 2 (h8.pos _ hg).1 _ _ _ _ (by simp)

theorem face_psd7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ) (c2 : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hW : W.getD w [] = (uvt sc 0 0 2).face c2)
    (hface : ∀ q ∈ s.samp 2, 0 ≤ (1 + 2 * dot3 s.P q.1 * dot3 s.P q.2 * dot3 q.1 q.2 - dot3 s.P q.1 ^ 2 -
      dot3 s.P q.2 ^ 2 - dot3 q.1 q.2 ^ 2) - c2 * (4 * (1 - dot3 s.P q.1) * (1 - dot3 s.P q.2) -
      (1 - dot3 s.P q.1 - dot3 s.P q.2 + dot3 q.1 q.2) ^ 2)) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply loc_psd (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W cols rows n 2 basis w hok
  intro q hq
  simp only [Sx, Ox, Cx, if_pos (show (2 : ℕ) < 7 by norm_num)] at hq ⊢
  rw [hW, one_mul]
  obtain ⟨hu, hv, ht⟩ := ev3_uvt sc h8 s 2 0 0 le_rfl (by norm_num) rfl rfl q
  rw [ev3_face _ _ _ _ _ _ _ hu hv ht]
  exact hface q hq


/-- Convex-turn blocks: the samples of `s1` group by their first member (two neighbours each). -/
theorem cvx_psd7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hbasis : ∀ i < n, basis.getD i (0, 0, 0) = (i, 0, 0))
    (hturn : ∀ m ∈ List.range 7,
      0 ≤ ev3 (W.getD w []) (crdG sc s 2 (s.cy m, s.cy (m + 1))).1 (crdG sc s 2 (s.cy m, s.cy (m + 1))).2.1
            (crdG sc s 2 (s.cy m, s.cy (m + 1))).2.2 +
          ev3 (W.getD w []) (crdG sc s 2 (s.cy m, s.cy (m + 7 - 1))).1 (crdG sc s 2 (s.cy m, s.cy (m + 7 - 1))).2.1
            (crdG sc s 2 (s.cy m, s.cy (m + 7 - 1))).2.2) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  set F : V3 × V3 → ℝ := fun q => ev3 (W.getD w []) (crdG sc s 2 q).1 (crdG sc s 2 q).2.1 (crdG sc s 2 q).2.2
  set G : List (V3 × List (V3 × V3)) :=
    (List.range 7).map (fun m => (s.cy m, [(s.cy m, s.cy (m + 1)), (s.cy m, s.cy (m + 7 - 1))]))
  apply matOf_psd_groups rows cols _ n G (fun q => F q / 14) (fun i c => cheb i (nx sc 0 (dot3 s.P c)))
  · intro g hg
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := hturn m hm
    linarith
  · intro i j hij hj
    rw [blockOK_entry (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W cols rows n _ hok hij hj]
    simp only [BSpec.parts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
    rw [hbasis i (by omega), hbasis j hj]
    simp only [Sx, Ox, Cx, if_pos (show (2 : ℕ) < 7 by norm_num)]
    push_cast; rw [one_mul]
    have hcr : ∀ q : V3 × V3, (crdG sc s 2 q).1 = nx sc 0 (dot3 s.P q.1) ∧ (crdG sc s 2 q).2.1 = nx sc 0 (dot3 s.P q.2) := by
      intro q; simp [crdG, paL, pbL]
    have hm3 : ∀ (k : ℕ) (q : V3 × V3), m3 (k, 0, 0) (crdG sc s 2 q).1 (crdG sc s 2 q).2.1 (crdG sc s 2 q).2.2 =
        cheb k (nx sc 0 (dot3 s.P q.1)) := by
      intro k q; simp only [m3, cheb_zero, (hcr q).1]; ring
    have hsamp : s.samp 2 = G.flatMap (fun g => g.2) := by
      simp only [Star7.samp, Star7.sS, G, List.flatMap_map]; norm_num
    have hlen : ((G.flatMap (fun g => g.2)).length : ℝ) = 14 := by
      simp [G, range7]
    rw [avg_eq_sum, hsamp, List.map_flatMap, sum_flatMap', hlen]
    simp only [G, List.map_map]
    apply sum_map_congr; intro m _
    simp only [Function.comp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hm3, F]
    ring

end Thomson.StarInst7

/-! # The star instance, part 5 (degree 7): BV Fourier blocks are Gram matrices

Claude, 2026-12-11. Tangent-plane complex coordinates `z(x) = (x·e₁, x·e₂)` for a frame of `P^⊥`;
`Re(z_m conj z_n) = ρ (t - u v)`, so `Re((z_m conj z_n)^l) = ρ^l q_l(u, v, t)` with the BV kernels `q_l`.
A Hadamard product of a PSD circulant (given by an exact LDLᵀ) and this Gram kernel is PSD. -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset ComplexConjugate
open Thomson.DualCert (Row rval PSDn ext)

noncomputable def fe1 (P A : V3) : V3 := fun k => A k - dot3 P A * P k
noncomputable def fe2 (P A : V3) : V3
  | 0 => P 1 * A 2 - P 2 * A 1
  | 1 => P 2 * A 0 - P 0 * A 2
  | 2 => P 0 * A 1 - P 1 * A 0

theorem frame_dot3 (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) :
    dot3 x (fe1 P A) * dot3 y (fe1 P A) + dot3 x (fe2 P A) * dot3 y (fe2 P A) =
      (1 - dot3 P A ^ 2) * (dot3 x y - dot3 x P * dot3 y P) := by
  simp only [dot3, Fin.sum_univ_three, fe1, fe2] at hP hA ⊢
  linear_combination (-(A 0)^2*(x 0)*(y 0) + (A 0)^2*(x 1)*(y 1) + (A 0)^2*(x 2)*(y 2) - (A 0)*(A 1)*(x 0)*(y 1) - (A 0)*(A 1)*(x 1)*(y 0) - (A 0)*(A 2)*(x 0)*(y 2) - (A 0)*(A 2)*(x 2)*(y 0) + (A 1)^2*(x 2)*(y 2) - (A 1)*(A 2)*(x 1)*(y 2) - (A 1)*(A 2)*(x 2)*(y 1) + (A 2)^2*(x 1)*(y 1) + (x 0)*(y 0)) * hP + (-(P 0)*(P 1)*(x 0)*(y 1) - (P 0)*(P 1)*(x 1)*(y 0) - (P 0)*(P 2)*(x 0)*(y 2) - (P 0)*(P 2)*(x 2)*(y 0) + (P 1)^2*(x 0)*(y 0) - (P 1)^2*(x 1)*(y 1) - (P 1)*(P 2)*(x 1)*(y 2) - (P 1)*(P 2)*(x 2)*(y 1) + (P 2)^2*(x 0)*(y 0) - (P 2)^2*(x 2)*(y 2) + (x 1)*(y 1) + (x 2)*(y 2)) * hA

noncomputable def ze (P A x : V3) : ℂ := ⟨dot3 x (fe1 P A), dot3 x (fe2 P A)⟩

theorem ze_re (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) :
    (ze P A x * conj (ze P A y)).re = (1 - dot3 P A ^ 2) * (dot3 x y - dot3 P x * dot3 P y) := by
  have h := frame_dot3 P A x y hP hA
  simp only [ze, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [dot3_comm P x, dot3_comm P y]; linear_combination h

theorem sq_re_form (a : ℂ) : a ^ 2 = 2 * (a.re : ℂ) * a - (Complex.normSq a : ℂ) := by
  apply Complex.ext <;> simp [sq, Complex.normSq, Complex.mul_re, Complex.mul_im] <;> ring

theorem pow_re_rec (a : ℂ) (l : ℕ) :
    (a ^ (l + 2)).re = 2 * a.re * (a ^ (l + 1)).re - Complex.normSq a * (a ^ l).re := by
  have : a ^ (l + 2) = 2 * (a.re : ℂ) * a ^ (l + 1) - (Complex.normSq a : ℂ) * a ^ l := by
    rw [show l + 2 = l + 1 + 1 by ring, pow_succ, show a ^ (l + 1) * a = a ^ l * a ^ 2 by ring, sq_re_form]
    ring
  rw [this, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.mul_re]
  simp [Complex.ofReal_re, Complex.ofReal_im]

theorem qreal_pow (a : ℂ) (ρ U V T : ℝ) (h1 : a.re = ρ * (T - U * V))
    (h2 : Complex.normSq a = ρ ^ 2 * ((1 - U ^ 2) * (1 - V ^ 2))) :
    ∀ l, (a ^ l).re = ρ ^ l * (qreal U V T l).1 ∧ (a ^ (l + 1)).re = ρ ^ (l + 1) * (qreal U V T l).2 := by
  intro l
  induction l with
  | zero => simp [qreal, h1]
  | succ l ih =>
    refine ⟨by simp only [qreal]; exact ih.2, ?_⟩
    rw [pow_re_rec, ih.1, ih.2, h1, h2]
    simp only [qreal]; ring

theorem qreal_diag (U : ℝ) : ∀ l, (qreal U U 1 l).1 = (1 - U ^ 2) ^ l ∧ (qreal U U 1 l).2 = (1 - U ^ 2) ^ (l + 1) := by
  intro l
  induction l with
  | zero => constructor <;> simp [qreal] <;> ring
  | succ l ih =>
    refine ⟨by simp only [qreal]; exact ih.2, ?_⟩
    simp only [qreal]; rw [ih.1, ih.2]; ring

/-- `Re(w_m conj w_n)` for `w = z^l` is `ρ^l` times the BV kernel (diagonal: `(1-u²)^l`). -/
theorem gram_q (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) (hx : dot3 x x = 1) (hy : dot3 y y = 1)
    (l : ℕ) :
    ((ze P A x) ^ l * conj ((ze P A y) ^ l)).re =
      (1 - dot3 P A ^ 2) ^ l * (qreal (dot3 P x) (dot3 P y) (dot3 x y) l).1 := by
  set ρ := 1 - dot3 P A ^ 2
  have e : (ze P A x) ^ l * conj ((ze P A y) ^ l) = (ze P A x * conj (ze P A y)) ^ l := by
    rw [map_pow, mul_pow]
  rw [e]
  refine (qreal_pow _ ρ (dot3 P x) (dot3 P y) (dot3 x y) (ze_re P A x y hP hA) ?_ l).1
  have hxx := ze_re P A x x hP hA
  have hyy := ze_re P A y y hP hA
  rw [hx] at hxx; rw [hy] at hyy
  rw [Complex.normSq_mul, Complex.normSq_conj]
  have nx' : Complex.normSq (ze P A x) = ρ * (1 - dot3 P x ^ 2) := by
    rw [Complex.normSq_apply]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hxx
    linear_combination hxx
  have ny' : Complex.normSq (ze P A y) = ρ * (1 - dot3 P y ^ 2) := by
    rw [Complex.normSq_apply]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hyy
    linear_combination hyy
  rw [nx', ny']; ring

/-! ## PSD of a circulant–Gram Hadamard product -/

theorem gram_had_psd (N : ℕ) (C : ℕ → ℕ → ℝ) (Ld : List (ℝ × (ℕ → ℝ)))
    (hC : ∀ m < N, ∀ n < N, C m n = (Ld.map (fun t => t.1 * t.2 m * t.2 n)).sum) (hd : ∀ t ∈ Ld, 0 ≤ t.1)
    (w : ℕ → ℂ) (f : ℕ → ℝ) :
    0 ≤ ∑ m ∈ range N, ∑ n ∈ range N, C m n * (w m * conj (w n)).re * f m * f n := by
  have e : ∑ m ∈ range N, ∑ n ∈ range N, C m n * (w m * conj (w n)).re * f m * f n =
      (Ld.map (fun t => t.1 * ((∑ m ∈ range N, t.2 m * (w m).re * f m) ^ 2 +
        (∑ m ∈ range N, t.2 m * (w m).im * f m) ^ 2))).sum := by
    have h1 : ∀ t : ℝ × (ℕ → ℝ), t.1 * ((∑ m ∈ range N, t.2 m * (w m).re * f m) ^ 2 +
        (∑ m ∈ range N, t.2 m * (w m).im * f m) ^ 2) =
        ∑ m ∈ range N, ∑ n ∈ range N, t.1 * t.2 m * t.2 n * (w m * conj (w n)).re * f m * f n := by
      intro t
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [List.map_congr_left (fun t _ => h1 t), list_sum_double]
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro n hn
    rw [hC m (Finset.mem_range.mp hm) n (Finset.mem_range.mp hn), ← sum_map_mul_r, ← sum_map_mul_r,
      ← sum_map_mul_r]
  rw [e]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hd t ht) (by positivity)


/-! ## BV frequency entries -/

/-- Parts of a BV frequency entry (diagonal spoke term and the three link offsets). -/
def fparts (cv : List ℚ) (wd : ℕ) (wk : List ℕ) (i j : ℕ) : List Part :=
  [⟨cv.getD 0 0 / 7, 0, (i, 0, 0), (j, 0, 0), wd⟩,
   ⟨2 * cv.getD 1 0 / 7, 2, (i, 0, 0), (0, j, 0), wk.getD 0 0⟩,
   ⟨2 * cv.getD 2 0 / 7, 3, (i, 0, 0), (0, j, 0), wk.getD 1 0⟩,
   ⟨2 * cv.getD 3 0 / 7, 4, (i, 0, 0), (0, j, 0), wk.getD 2 0⟩]

def dmin7 (d : ℕ) : ℕ := min d (7 - d)
def cvAt (cv : List ℚ) (m n : ℕ) : ℚ := cv.getD (dmin7 ((n + 7 - m) % 7)) 0

noncomputable def um (s : Star7) (m : ℕ) : ℝ := dot3 s.P (s.cy m)
noncomputable def Qf (s : Star7) (l m n : ℕ) : ℝ :=
  if m = n then (1 - um s m ^ 2) ^ l else (qreal (um s m) (um s n) (dot3 (s.cy m) (s.cy n)) l).1

theorem ev3_dgp (sc : Scheme) (a l : ℕ) (x y z X : ℝ) (hx : ev3 (crd3 sc a 0) x y z = X) :
    ev3 (dgp sc a l) x y z = (1 - X ^ 2) ^ l := by
  induction l with
  | zero => simp [dgp, ev3_one]
  | succ l ih => rw [dgp, ev3_mulN, ih, ev3_linN]; simp [ev3_mulN, hx, ev3_one]; ring

theorem fourier_val (sc : Scheme) (h8 : SC7 sc) (s : Star7) (l : ℕ) (cv : List ℚ) (wd : ℕ) (wk : List ℕ)
    (W : List CS3) (i j : ℕ) (hwd : W.getD wd [] = dgp sc 0 l)
    (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
    (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l) :
    ((fparts cv wd wk i j).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 49) * ∑ m ∈ range 7, ∑ n ∈ range 7,
        (cvAt cv m n : ℝ) * Qf s l m n * cheb i (nx sc 0 (um s m)) * cheb j (nx sc 0 (um s n)) := by
  -- pointwise values of the five averages
  have hC : avg (Sx s 0) (fun q => Ox 0 q * ev3 (W.getD wd []) (Cx sc s 0 q).1 (Cx sc s 0 q).2.1 (Cx sc s 0 q).2.2 *
      m3 (i, 0, 0) (Cx sc s 0 q).1 (Cx sc s 0 q).2.1 (Cx sc s 0 q).2.2 * m3 (j, 0, 0) (Cx sc s 0 q).1 (Cx sc s 0 q).2.1 (Cx sc s 0 q).2.2) =
      avg s.sC (fun q => (1 - dot3 q.1 q.2 ^ 2) ^ l * cheb i (nx sc 0 (dot3 q.1 q.2)) * cheb j (nx sc 0 (dot3 q.1 q.2))) := by
    simp only [Sx, Ox, Cx, if_pos (show (0 : ℕ) < 7 by norm_num), Star7.samp, if_pos rfl]
    apply avg_congr; intro q _
    have hc : crdG sc s 0 q = (nx sc 0 (dot3 q.1 q.2), 0, 0) := by simp [crdG]
    rw [hc, hwd, ev3_dgp sc 0 l _ _ _ (dot3 q.1 q.2) (ev3_crd3 sc 0 0 (h8.pos 0 (by norm_num)).1 _ _ _ _ (by simp))]
    simp only [m3, cheb_zero]; ring
  have hS : ∀ (d : ℕ) (g : ℕ), g = d + 1 → 2 ≤ g → g < 5 → ∀ w : ℕ, W.getD w [] = (uvt sc 0 0 g).q l →
      avg (Sx s g) (fun q => Ox g q * ev3 (W.getD w []) (Cx sc s g q).1 (Cx sc s g q).2.1 (Cx sc s g q).2.2 *
        m3 (i, 0, 0) (Cx sc s g q).1 (Cx sc s g q).2.1 (Cx sc s g q).2.2 * m3 (0, j, 0) (Cx sc s g q).1 (Cx sc s g q).2.1 (Cx sc s g q).2.2) =
      avg (s.samp g) (fun q => (qreal (dot3 s.P q.1) (dot3 s.P q.2) (dot3 q.1 q.2) l).1 *
        cheb i (nx sc 0 (dot3 s.P q.1)) * cheb j (nx sc 0 (dot3 s.P q.2))) := by
    intro d g _ hg2 hg6 w hw
    have hg8 : g < 7 := by omega
    simp only [Sx, Ox, Cx, if_pos hg8]
    apply avg_congr; intro q _
    have hpa : paL.getD g 0 = 0 := by interval_cases g <;> rfl
    have hpb : pbL.getD g 0 = 0 := by interval_cases g <;> rfl
    obtain ⟨hu, hv, ht⟩ := ev3_uvt sc h8 s g 0 0 hg2 hg8 hpa hpb q
    rw [hw, UVT.q, (ev3_qpair _ _ _ _ _ _ _ hu hv ht l).1]
    have hc1 : (crdG sc s g q).1 = nx sc 0 (dot3 s.P q.1) := by
      simp only [crdG, if_neg (show ¬ g < 2 by omega), hpa]
    have hc2 : (crdG sc s g q).2.1 = nx sc 0 (dot3 s.P q.2) := by
      simp only [crdG, if_neg (show ¬ g < 2 by omega), hpb]
    simp only [m3, cheb_zero, hc1, hc2]; ring
  simp only [fparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  rw [hC, hS 1 2 rfl (by norm_num) (by norm_num) _ hw1, hS 2 3 rfl (by norm_num) (by norm_num) _ hw2,
    hS 3 4 rfl (by norm_num) (by norm_num) _ hw3]
  simp only [Star7.samp, Star7.sC, Star7.sS, avg, range7, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
    List.length_nil, Star7.cy, m7, Finset.sum_range_succ, Finset.sum_range_zero, Qf, um, cvAt, dmin7]
  norm_num
  ring


theorem qreal_symm (U V T : ℝ) : ∀ l, qreal U V T l = qreal V U T l := by
  intro l
  induction l with
  | zero => simp [qreal]; ring
  | succ l ih => simp only [qreal, ih]; ring_nf

theorem cvAt_symm (cv : List ℚ) (m n : ℕ) (hm : m < 7) (hn : n < 7) : cvAt cv m n = cvAt cv n m := by
  have : dmin7 ((n + 7 - m) % 7) = dmin7 ((m + 7 - n) % 7) := by
    interval_cases m <;> interval_cases n <;> rfl
  unfold cvAt; rw [this]

theorem Qf_symm (s : Star7) (l m n : ℕ) : Qf s l m n = Qf s l n m := by
  unfold Qf
  by_cases h : m = n
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), qreal_symm, dot3_comm]

/-- Value of the BV frequency matrix, symmetric form. -/
noncomputable def Ef (cv : List ℚ) (sc : Scheme) (s : Star7) (l i j : ℕ) : ℝ :=
  (1 / 49) * ∑ m ∈ range 7, ∑ n ∈ range 7,
    (cvAt cv m n : ℝ) * Qf s l m n * cheb i (nx sc 0 (um s m)) * cheb j (nx sc 0 (um s n))

theorem Ef_symm (cv : List ℚ) (sc : Scheme) (s : Star7) (l i j : ℕ) : Ef cv sc s l i j = Ef cv sc s l j i := by
  unfold Ef
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m hm
  apply Finset.sum_congr rfl; intro n hn
  rw [cvAt_symm cv n m (Finset.mem_range.mp hn) (Finset.mem_range.mp hm), Qf_symm]; ring

theorem freq_psd7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s)
    (hP : dot3 s.P s.P = 1) (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (A : V3) (hA : dot3 A A = 1)
    (hρ : 0 < 1 - dot3 s.P A ^ 2)
    (W : List CS3) (cols : List ℕ) (rows : List (List Row)) (n l : ℕ) (cv : List ℚ) (wd : ℕ) (wk : List ℕ)
    (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows n (.gen P) = true)
    (hPP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] = fparts cv wd wk i j)
    (hwd : W.getD wd [] = dgp sc 0 l)
    (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
    (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l)
    (Ld : List (ℚ × List ℚ))
    (hLd : ∀ m < 7, ∀ n < 7, cvAt cv m n = (Ld.map (fun t => t.1 * t.2.getD m 0 * t.2.getD n 0)).sum)
    (hd : ∀ t ∈ Ld, 0 ≤ t.1) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  have hE : ∀ i j, i < n → j < n → matOf rows cols (ext (yv sc s)) i j = Ef cv sc s l i j := by
    have key : ∀ i j, i ≤ j → j < n → rval (rowAt rows i j) (fun k => ext (yv sc s) (cols.getD k 0)) = Ef cv sc s l i j := by
      intro i j hij hj
      rw [blockOK_entry (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W cols rows n _ hok hij hj]
      simp only [BSpec.parts]
      rw [hPP j hj i hij, fourier_val sc h8 s l cv wd wk W i j hwd hw1 hw2 hw3]
      rfl
    intro i j hi hj
    unfold matOf
    split_ifs with h
    · exact key i j h hj
    · rw [key j i (by omega) hi, Ef_symm]
  intro v
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by
    rw [hE i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]))]
  set w : ℕ → ℂ := fun m => (ze s.P A (s.cy m)) ^ l
  set f : ℕ → ℝ := fun m => ∑ i ∈ range n, v i * cheb i (nx sc 0 (um s m))
  have hρl : (1 - dot3 s.P A ^ 2) ^ l ≠ 0 := pow_ne_zero _ hρ.ne'
  have hQ : ∀ m k, Qf s l m k = (w m * conj (w k)).re / (1 - dot3 s.P A ^ 2) ^ l := by
    intro m k
    simp only [w]
    rw [gram_q s.P A (s.cy m) (s.cy k) hP hA (hcu m) (hcu k) l]
    unfold Qf um
    split_ifs with hmn
    · subst hmn; rw [hcu m, (qreal_diag _ l).1]; field_simp
    · field_simp
  have swap4 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℝ), ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range 7, ∑ d ∈ range 7, F a b c d =
      ∑ c ∈ range 7, ∑ d ∈ range 7, ∑ b ∈ range n, ∑ a ∈ range n, F a b c d := by
    intro F
    calc _ = ∑ a ∈ range n, ∑ c ∈ range 7, ∑ b ∈ range n, ∑ d ∈ range 7, F a b c d := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a ∈ range n, ∑ c ∈ range 7, ∑ d ∈ range 7, ∑ b ∈ range n, F a b c d := by
            apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
      _ = ∑ c ∈ range 7, ∑ a ∈ range n, ∑ d ∈ range 7, ∑ b ∈ range n, F a b c d := Finset.sum_comm
      _ = ∑ c ∈ range 7, ∑ d ∈ range 7, ∑ a ∈ range n, ∑ b ∈ range n, F a b c d := by
            apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
      _ = _ := by
            apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; exact Finset.sum_comm
  have e : ∑ i ∈ range n, ∑ j ∈ range n, v i * Ef cv sc s l i j * v j =
      (1 / 49) / (1 - dot3 s.P A ^ 2) ^ l *
        ∑ m ∈ range 7, ∑ k ∈ range 7, ((cvAt cv m k : ℚ) : ℝ) * (w m * conj (w k)).re * f m * f k := by
    unfold Ef
    simp only [f, hQ, Finset.mul_sum, Finset.sum_mul]
    rw [swap4]
    apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    field_simp
    all_goals ring
  rw [e]
  apply mul_nonneg (div_nonneg (by norm_num) (pow_nonneg hρ.le _))
  apply gram_had_psd 7 (fun m k => ((cvAt cv m k : ℚ) : ℝ))
    (Ld.map (fun t => (((t.1 : ℚ) : ℝ), (fun m => ((t.2.getD m 0 : ℚ) : ℝ)))))
  · intro m hm k hk
    rw [hLd m hm k hk, Rat.cast_list_sum, List.map_map, List.map_map]
    apply sum_map_congr; intro t _
    simp
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    show (0 : ℝ) ≤ ((t'.1 : ℚ) : ℝ)
    exact_mod_cast hd t' ht'

end Thomson.StarInst7

/-! # The star instance, part 6 (degree 7): BV collective blocks are Gram matrices

Claude, 2026-12-11. Labels `P` (constant, only for `l = 0`), `C s`, `O s`; the collective block at
order `l` is `ρ^{-l} Re⟨V_a, V_b⟩` with `V_P = 1`, `V_{C s} = (1/7) Σ_m T_s(x̂_m) z_m^l`,
`V_{O s} = (1/2) Σ_j T_s(x̂_{o_j}) z_{o_j}^l`. -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset ComplexConjugate
open Thomson.DualCert (Row rval PSDn ext)

inductive Lab
  | P
  | C (s : ℕ)
  | O (s : ℕ)

def labs (l size : ℕ) : List Lab :=
  (if l = 0 then [Lab.P] else []) ++ (List.range size).map Lab.C ++ (List.range size).map Lab.O

def cparts (wone wdC wdO : ℕ) (wk : List ℕ) (wco woo : ℕ) : Lab → Lab → List Part
  | .P, .P => [⟨1, 0, (0, 0, 0), (0, 0, 0), wone⟩]
  | .P, .C t => [⟨1, 0, (t, 0, 0), (0, 0, 0), wone⟩]
  | .P, .O t => [⟨1, 1, (t, 0, 0), (0, 0, 0), wone⟩]
  | .C s, .C t => fparts [1, 1, 1, 1] wdC wk s t
  | .O s, .O t => [⟨1 / 3, 1, (s, 0, 0), (t, 0, 0), wdO⟩, ⟨2 / 3, 6, (s, 0, 0), (0, t, 0), woo⟩]
  | .C s, .O t => [⟨1, 5, (s, 0, 0), (0, t, 0), wco⟩]
  | _, _ => []

noncomputable def xC (sc : Scheme) (s : Star7) (m : ℕ) : ℝ := nx sc 0 (dot3 s.P (s.cy m))
noncomputable def xO (sc : Scheme) (s : Star7) (j : Fin 3) : ℝ := nx sc 1 (dot3 s.P (s.o j))

noncomputable def oo3 (s : Star7) (j : ℕ) : V3 := if j = 0 then s.o 0 else if j = 1 then s.o 1 else s.o 2

noncomputable def Vg (sc : Scheme) (s : Star7) (A : V3) (l : ℕ) : Lab → ℂ
  | .P => 1
  | .C t => ((1 / 7 : ℝ) : ℂ) * ∑ m ∈ range 7, (cheb t (xC sc s m) : ℂ) * (ze s.P A (s.cy m)) ^ l
  | .O t => ((1 / 3 : ℝ) : ℂ) * ∑ j ∈ range 3, (cheb t (nx sc 1 (dot3 s.P (oo3 s j))) : ℂ) * (ze s.P A (oo3 s j)) ^ l

/-- Gram matrices of complex vectors (real parts) are PSD. -/
theorem gram_re_psd (n : ℕ) (V : ℕ → ℂ) (M : ℕ → ℕ → ℝ) (hM : ∀ i < n, ∀ j < n, M i j = (V i * conj (V j)).re) :
    PSDn M n := by
  intro v
  have e : ∑ i ∈ range n, ∑ j ∈ range n, v i * M i j * v j =
      (∑ i ∈ range n, v i * (V i).re) ^ 2 + (∑ i ∈ range n, v i * (V i).im) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [hM i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [e]; positivity


def labAt (l size i : ℕ) : Lab :=
  if l = 0 then (if i = 0 then .P else if i - 1 < size then .C (i - 1) else .O (i - 1 - size))
  else (if i < size then .C i else .O (i - size))

def Lab.kind : Lab → ℕ
  | .P => 0
  | .C _ => 1
  | .O _ => 2

theorem labAt_mono (l size i j : ℕ) (hij : i ≤ j) : (labAt l size i).kind ≤ (labAt l size j).kind := by
  unfold labAt
  split_ifs <;> simp [Lab.kind] <;> omega

/-! ## Values of the collective entries -/

section coll
variable (sc : Scheme) (h8 : SC7 sc) (s : Star7) (A : V3) (hP : dot3 s.P s.P = 1) (hA : dot3 A A = 1)
  (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (hou : ∀ j, dot3 (s.o j) (s.o j) = 1)
  (l : ℕ) (W : List CS3) (wone wdC wdO wco woo : ℕ) (wk : List ℕ)
  (hwone : W.getD wone [] = one3) (hwdC : W.getD wdC [] = dgp sc 0 l) (hwdO : W.getD wdO [] = dgp sc 1 l)
  (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
  (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l)
  (hwco : W.getD wco [] = (uvt sc 0 1 5).q l) (hwoo : W.getD woo [] = (uvt sc 1 1 6).q l)

include hP hA in
theorem ze_gram (x y : V3) (hx : dot3 x x = 1) (hy : dot3 y y = 1) :
    ((ze s.P A x) ^ l * conj ((ze s.P A y) ^ l)).re =
      (1 - dot3 s.P A ^ 2) ^ l * (qreal (dot3 s.P x) (dot3 s.P y) (dot3 x y) l).1 :=
  gram_q s.P A x y hP hA hx hy l

include h8 hwdO hwoo in
theorem coll_OO (t u : ℕ) :
    ((cparts wone wdC wdO wk wco woo (.O t) (.O u)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 9) * ((1 - dot3 s.P (s.o 0) ^ 2) ^ l * cheb t (xO sc s 0) * cheb u (xO sc s 0) +
        (1 - dot3 s.P (s.o 1) ^ 2) ^ l * cheb t (xO sc s 1) * cheb u (xO sc s 1) +
        (1 - dot3 s.P (s.o 2) ^ 2) ^ l * cheb t (xO sc s 2) * cheb u (xO sc s 2) +
        (qreal (dot3 s.P (s.o 0)) (dot3 s.P (s.o 1)) (dot3 (s.o 0) (s.o 1)) l).1 * cheb t (xO sc s 0) * cheb u (xO sc s 1) +
        (qreal (dot3 s.P (s.o 1)) (dot3 s.P (s.o 0)) (dot3 (s.o 1) (s.o 0)) l).1 * cheb t (xO sc s 1) * cheb u (xO sc s 0) +
        (qreal (dot3 s.P (s.o 0)) (dot3 s.P (s.o 2)) (dot3 (s.o 0) (s.o 2)) l).1 * cheb t (xO sc s 0) * cheb u (xO sc s 2) +
        (qreal (dot3 s.P (s.o 2)) (dot3 s.P (s.o 0)) (dot3 (s.o 2) (s.o 0)) l).1 * cheb t (xO sc s 2) * cheb u (xO sc s 0) +
        (qreal (dot3 s.P (s.o 1)) (dot3 s.P (s.o 2)) (dot3 (s.o 1) (s.o 2)) l).1 * cheb t (xO sc s 1) * cheb u (xO sc s 2) +
        (qreal (dot3 s.P (s.o 2)) (dot3 s.P (s.o 1)) (dot3 (s.o 2) (s.o 1)) l).1 * cheb t (xO sc s 2) * cheb u (xO sc s 1)) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 7 by norm_num), if_pos (show (6 : ℕ) < 7 by norm_num), hwdO, hwoo]
  have h1 : ∀ q : V3 × V3, crdG sc s 1 q = (nx sc 1 (dot3 q.1 q.2), 0, 0) := by intro q; simp [crdG]
  have hO := ev3_uvt sc h8 s 6 1 1 (by norm_num) (by norm_num) rfl rfl
  have hc6 : ∀ q : V3 × V3, (crdG sc s 6 q).1 = nx sc 1 (dot3 s.P q.1) ∧ (crdG sc s 6 q).2.1 = nx sc 1 (dot3 s.P q.2) := by
    intro q; simp only [crdG, if_neg (show ¬ (6 : ℕ) < 2 by norm_num)]; exact ⟨rfl, rfl⟩
  rw [avg_congr (s.samp 1) _ (fun q => (1 - dot3 q.1 q.2 ^ 2) ^ l * cheb t (nx sc 1 (dot3 q.1 q.2)) * cheb u (nx sc 1 (dot3 q.1 q.2)))
    (fun q _ => by
      rw [h1, ev3_dgp sc 1 l _ _ _ (dot3 q.1 q.2) (ev3_crd3 sc 1 0 (h8.pos 1 (by norm_num)).1 _ _ _ _ (by simp))]
      simp only [m3, cheb_zero]; ring)]
  rw [avg_congr (s.samp 6) _ (fun q => (qreal (dot3 s.P q.1) (dot3 s.P q.2) (dot3 q.1 q.2) l).1 * cheb t (nx sc 1 (dot3 s.P q.1)) *
      cheb u (nx sc 1 (dot3 s.P q.2)))
    (fun q _ => by
      obtain ⟨hu, hv, ht⟩ := hO q
      rw [UVT.q, (ev3_qpair _ _ _ _ _ _ _ hu hv ht l).1]
      simp only [m3, cheb_zero, (hc6 q).1, (hc6 q).2]; ring)]
  simp only [Star7.samp, Star7.sO, Star7.sOO, avg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, xO]
  norm_num
  ring


include h8 hwco in
theorem coll_CO (t u : ℕ) :
    ((cparts wone wdC wdO wk wco woo (.C t) (.O u)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 21) * ∑ m ∈ range 7, ((qreal (dot3 s.P (s.cy m)) (dot3 s.P (s.o 0)) (dot3 (s.cy m) (s.o 0)) l).1 *
        cheb t (xC sc s m) * cheb u (xO sc s 0) +
        (qreal (dot3 s.P (s.cy m)) (dot3 s.P (s.o 1)) (dot3 (s.cy m) (s.o 1)) l).1 * cheb t (xC sc s m) * cheb u (xO sc s 1) +
        (qreal (dot3 s.P (s.cy m)) (dot3 s.P (s.o 2)) (dot3 (s.cy m) (s.o 2)) l).1 * cheb t (xC sc s m) * cheb u (xO sc s 2)) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  simp only [Sx, Ox, Cx, if_pos (show (5 : ℕ) < 7 by norm_num), hwco]
  have hO := ev3_uvt sc h8 s 5 0 1 (by norm_num) (by norm_num) rfl rfl
  have hc5 : ∀ q : V3 × V3, (crdG sc s 5 q).1 = nx sc 0 (dot3 s.P q.1) ∧ (crdG sc s 5 q).2.1 = nx sc 1 (dot3 s.P q.2) := by
    intro q; simp only [crdG, if_neg (show ¬ (5 : ℕ) < 2 by norm_num)]; exact ⟨rfl, rfl⟩
  rw [avg_congr (s.samp 5) _ (fun q => (qreal (dot3 s.P q.1) (dot3 s.P q.2) (dot3 q.1 q.2) l).1 * cheb t (nx sc 0 (dot3 s.P q.1)) *
      cheb u (nx sc 1 (dot3 s.P q.2)))
    (fun q _ => by
      obtain ⟨hu, hv, ht⟩ := hO q
      rw [UVT.q, (ev3_qpair _ _ _ _ _ _ _ hu hv ht l).1]
      simp only [m3, cheb_zero, (hc5 q).1, (hc5 q).2]; ring)]
  simp only [Star7.samp, Star7.sCO, avg, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, xC, xO, Star7.cy, m7]
  norm_num
  ring

include hwone in
theorem coll_PP :
    ((cparts wone wdC wdO wk wco woo .P .P).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum = 1 := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal, hwone]
  simp only [Sx, Ox, if_pos (show (0 : ℕ) < 7 by norm_num), ev3_one, m3, cheb_zero]
  rw [show (fun _ : V3 × V3 => (1 : ℝ) * 1 * (1 * 1 * 1) * (1 * 1 * 1)) = (fun _ => (1 : ℝ)) by funext; ring,
    avg_const _ (samp_ne_nil s 0)]
  norm_num

include hwone in
theorem coll_PC (t : ℕ) :
    ((cparts wone wdC wdO wk wco woo .P (.C t)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 7) * ∑ m ∈ range 7, cheb t (xC sc s m) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal, hwone]
  simp only [Sx, Ox, Cx, if_pos (show (0 : ℕ) < 7 by norm_num), ev3_one]
  simp only [Star7.samp, Star7.sC, avg, range7, crdG, if_pos (show (0 : ℕ) < 2 by norm_num), m3, cheb_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, xC, Star7.cy, m7, if_true]
  norm_num
  ring

include hwone in
theorem coll_PO (t : ℕ) :
    ((cparts wone wdC wdO wk wco woo .P (.O t)).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum =
      (1 / 3) * (cheb t (xO sc s 0) + cheb t (xO sc s 1) + cheb t (xO sc s 2)) := by
  simp only [cparts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal, hwone]
  simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 7 by norm_num), ev3_one]
  simp only [Star7.samp, Star7.sO, avg, crdG, if_pos (show (1 : ℕ) < 2 by norm_num), m3, cheb_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, xO]
  norm_num
  ring


theorem re_cmul (c d : ℝ) (X Y : ℂ) : (((c : ℂ) * X) * conj ((d : ℂ) * Y)).re = c * d * (X * conj Y).re := by
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem re_sum_sum (S T : Finset ℕ) (a b : ℕ → ℝ) (w v : ℕ → ℂ) :
    ((∑ m ∈ S, (a m : ℂ) * w m) * conj (∑ n ∈ T, (b n : ℂ) * v n)).re =
      ∑ m ∈ S, ∑ n ∈ T, a m * b n * (w m * conj (v n)).re := by
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro n _
  have := re_cmul (a m) (b n) (w m) (v n)
  rw [map_mul, Complex.conj_ofReal] at this ⊢
  rw [← this]

include hP hA in
theorem gq (x y : V3) (hx : dot3 x x = 1) (hy : dot3 y y = 1) :
    ((ze s.P A x) ^ l * conj ((ze s.P A y) ^ l)).re =
      (1 - dot3 s.P A ^ 2) ^ l * (if x = y then (1 - dot3 s.P x ^ 2) ^ l else (qreal (dot3 s.P x) (dot3 s.P y) (dot3 x y) l).1) := by
  rw [gram_q s.P A x y hP hA hx hy l]
  split_ifs with h
  · subst h; rw [hx, (qreal_diag _ l).1]
  · rfl

end coll



theorem Qf_eq (s : Star7) (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (l m n : ℕ) :
    Qf s l m n = (qreal (um s m) (um s n) (dot3 (s.cy m) (s.cy n)) l).1 := by
  unfold Qf
  split_ifs with h
  · subst h; rw [hcu m, (qreal_diag _ l).1]
  · rfl

theorem cvAt_ones (m n : ℕ) (hm : m < 7) (hn : n < 7) : cvAt [1, 1, 1, 1] m n = 1 := by
  interval_cases m <;> interval_cases n <;> rfl

section collg
variable (sc : Scheme) (h8 : SC7 sc) (s : Star7) (A : V3) (hP : dot3 s.P s.P = 1) (hA : dot3 A A = 1)
  (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1) (hou : ∀ j, dot3 (s.o j) (s.o j) = 1)
  (l : ℕ) (W : List CS3) (wone wdC wdO wco woo : ℕ) (wk : List ℕ)
  (hwone : W.getD wone [] = one3) (hwdC : W.getD wdC [] = dgp sc 0 l) (hwdO : W.getD wdO [] = dgp sc 1 l)
  (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
  (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l)
  (hwco : W.getD wco [] = (uvt sc 0 1 5).q l) (hwoo : W.getD woo [] = (uvt sc 1 1 6).q l)

set_option maxHeartbeats 4000000 in
include h8 hP hA hcu hou hwone hwdC hwdO hw1 hw2 hw3 hwco hwoo in
theorem coll_gram (a b : Lab) (hab : a.kind ≤ b.kind) (hPa : a = .P → l = 0) (hPb : b = .P → l = 0) :
    ((cparts wone wdC wdO wk wco woo a b).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum *
      (1 - dot3 s.P A ^ 2) ^ l = (Vg sc s A l a * conj (Vg sc s A l b)).re := by
  have hoo : ∀ j, dot3 (oo3 s j) (oo3 s j) = 1 := by intro j; unfold oo3; split_ifs <;> exact hou _
  have ho0 : oo3 s 0 = s.o 0 := rfl
  have ho1 : oo3 s 1 = s.o 1 := rfl
  have ho2 : oo3 s 2 = s.o 2 := rfl
  have gq' : ∀ x y : V3, dot3 x x = 1 → dot3 y y = 1 → ((ze s.P A x) ^ l * conj ((ze s.P A y) ^ l)).re =
      (1 - dot3 s.P A ^ 2) ^ l * (qreal (dot3 s.P x) (dot3 s.P y) (dot3 x y) l).1 :=
    fun x y hx hy => gram_q s.P A x y hP hA hx hy l
  cases a with
  | P =>
    have hl := hPa rfl; subst hl
    cases b with
    | P => rw [coll_PP sc s W wone wdC wdO wco woo wk hwone]; simp [Vg]
    | C t =>
      rw [coll_PC sc s W wone wdC wdO wco woo wk hwone]
      simp only [Vg, pow_zero, mul_one, one_mul, map_mul, Complex.conj_ofReal, map_sum]
      rw [Complex.mul_re, Complex.re_sum, Complex.im_sum]
      simp [Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum]
    | O t =>
      rw [coll_PO sc s W wone wdC wdO wco woo wk hwone]
      simp only [Vg, pow_zero, mul_one, one_mul, map_mul, Complex.conj_ofReal, map_sum]
      rw [Complex.mul_re, Complex.re_sum, Complex.im_sum]
      simp [Complex.ofReal_re, Complex.ofReal_im, Finset.sum_range_succ, oo3, xO] <;> ring
  | C t =>
    cases b with
    | P => simp [Lab.kind] at hab
    | C u =>
      show ((fparts [1, 1, 1, 1] wdC wk t u).map (fun p => partVal (Sx s) Ox (Cx sc s) W p)).sum * _ = _
      rw [fourier_val sc h8 s l [1, 1, 1, 1] wdC wk W t u hwdC hw1 hw2 hw3]
      simp only [Vg]
      rw [re_cmul, re_sum_sum]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n hn
      rw [gq' _ _ (hcu m) (hcu n), cvAt_ones m n (Finset.mem_range.mp hm) (Finset.mem_range.mp hn), Qf_eq s hcu]
      simp only [um, xC]; push_cast; ring
    | O u =>
      rw [coll_CO sc h8 s l W wone wdC wdO wco woo wk hwco]
      simp only [Vg]
      rw [re_cmul, re_sum_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ho0, ho1, ho2]
      simp only [gq' _ _ (hcu _) (hou _), xC, xO]
      ring
  | O t =>
    cases b with
    | P => simp [Lab.kind] at hab
    | C u => simp [Lab.kind] at hab
    | O u =>
      rw [coll_OO sc h8 s l W wone wdC wdO wco woo wk hwdO hwoo]
      simp only [Vg]
      rw [re_cmul, re_sum_sum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ho0, ho1, ho2]
      simp only [gq' _ _ (hou _) (hou _), hou, xO]
      rw [(qreal_diag (dot3 s.P (s.o 0)) l).1, (qreal_diag (dot3 s.P (s.o 1)) l).1, (qreal_diag (dot3 s.P (s.o 2)) l).1]
      ring

end collg


theorem labAt_P (l size i : ℕ) (h : labAt l size i = .P) : l = 0 := by
  unfold labAt at h
  split_ifs at h with h1 <;> first | exact h1 | cases h

set_option maxHeartbeats 1000000 in
theorem coll_psd7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (A : V3)
    (hP : dot3 s.P s.P = 1) (hA : dot3 A A = 1) (hcu : ∀ m, dot3 (s.cy m) (s.cy m) = 1)
    (hou : ∀ j, dot3 (s.o j) (s.o j) = 1) (hρ : 0 < 1 - dot3 s.P A ^ 2)
    (l size n : ℕ) (W : List CS3) (cols : List ℕ) (rows : List (List Row))
    (wone wdC wdO wco woo : ℕ) (wk : List ℕ)
    (hwone : W.getD wone [] = one3) (hwdC : W.getD wdC [] = dgp sc 0 l) (hwdO : W.getD wdO [] = dgp sc 1 l)
    (hw1 : W.getD (wk.getD 0 0) [] = (uvt sc 0 0 2).q l) (hw2 : W.getD (wk.getD 1 0) [] = (uvt sc 0 0 3).q l)
    (hw3 : W.getD (wk.getD 2 0) [] = (uvt sc 0 0 4).q l)
    (hwco : W.getD wco [] = (uvt sc 0 1 5).q l) (hwoo : W.getD woo [] = (uvt sc 1 1 6).q l)
    (P : List (List (List Part))) (hok : blockOK sc.mom sc.supp W cols rows n (.gen P) = true)
    (hPP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] =
      cparts wone wdC wdO wk wco woo (labAt l size i) (labAt l size j)) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  have hρl : 0 < (1 - dot3 s.P A ^ 2) ^ l := pow_pos hρ l
  have kij : ∀ i j, i ≤ j → j < n →
      rval (rowAt rows i j) (fun k => ext (yv sc s) (cols.getD k 0)) * (1 - dot3 s.P A ^ 2) ^ l =
        (Vg sc s A l (labAt l size i) * conj (Vg sc s A l (labAt l size j))).re := by
    intro i j hij hj
    rw [blockOK_entry (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W cols rows n _ hok hij hj]
    simp only [BSpec.parts]
    rw [hPP j hj i hij]
    exact coll_gram sc h8 s A hP hA hcu hou l W wone wdC wdO wco woo wk hwone hwdC hwdO hw1 hw2 hw3 hwco hwoo
      (labAt l size i) (labAt l size j) (labAt_mono l size i j hij) (labAt_P l size i) (labAt_P l size j)
  have key : ∀ i j, i < n → j < n → matOf rows cols (ext (yv sc s)) i j =
      (Vg sc s A l (labAt l size i) * conj (Vg sc s A l (labAt l size j))).re / (1 - dot3 s.P A ^ 2) ^ l := by
    intro i j hi hj
    rw [eq_div_iff hρl.ne']
    unfold matOf
    split_ifs with h
    · exact kij i j h hj
    · rw [kij j i (by omega) hi, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  set c : ℝ := 1 / Real.sqrt ((1 - dot3 s.P A ^ 2) ^ l)
  have hc : c * c = 1 / (1 - dot3 s.P A ^ 2) ^ l := by
    simp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hρl.le]
  apply gram_re_psd n (fun i => Vg sc s A l (labAt l size i) * (c : ℂ))
  intro i hi j hj
  rw [key i j hi hj, map_mul, Complex.conj_ofReal]
  have e : Vg sc s A l (labAt l size i) * (c : ℂ) * (conj (Vg sc s A l (labAt l size j)) * (c : ℂ)) =
      (Vg sc s A l (labAt l size i) * conj (Vg sc s A l (labAt l size j))) * ((c * c : ℝ) : ℂ) := by
    push_cast; ring
  have hre : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => by simp [Complex.mul_re]
  rw [e, hre, hc]
  ring

end Thomson.StarInst7

/-! # The star instance, part 7 (degree 7): face-azimuth row, convex turns in value form, boxes, objective

Claude, 2026-12-11. The remaining ingredients of the degree-7 assembly: the face-azimuth row is
nonnegative given the azimuth-sum bound, convex-turn blocks given the turn inequality in actual dots,
every variable of the moment vector lies in its box, and the objective evaluates to the star energy. -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext lev Mf loc PB)

/-- Value of a part with trivial Chebyshev factors on a non-chord type. -/
theorem partVal00 (sc : Scheme) (s : Star7) (W : List CS3) (c : ℚ) (g w : ℕ) (hg : g < 7) :
    partVal (Sx s) Ox (Cx sc s) W ⟨c, g, (0, 0, 0), (0, 0, 0), w⟩ =
      c * avg (s.samp g) (fun q => ev3 (W.getD w []) (crdG sc s g q).1 (crdG sc s g q).2.1 (crdG sc s g q).2.2) := by
  unfold partVal
  simp only [Sx, Ox, Cx, if_pos hg]
  congr 1
  apply avg_congr; intro q _
  simp [m3, cheb_zero]

/-! ## The face-azimuth row -/

/-- A three-variable Chebyshev series evaluated at the normalised coordinates of an `s1` sample. -/
noncomputable def polyAt (sc : Scheme) (s : Star7) (F : CS3) (q : V3 × V3) : ℝ :=
  ev3 F (nx sc 0 (dot3 s.P q.1)) (nx sc 0 (dot3 s.P q.2)) (nx sc 2 (dot3 q.1 q.2))

theorem crdG2 (sc : Scheme) (s : Star7) (q : V3 × V3) :
    crdG sc s 2 q = (nx sc 0 (dot3 s.P q.1), nx sc 0 (dot3 s.P q.2), nx sc 2 (dot3 q.1 q.2)) := by
  simp only [crdG, if_neg (show ¬ (2 : ℕ) < 2 by norm_num)]; rfl

/-- Face-azimuth row: `K - avg_{s1} F ≥ 0` for the series `F = W[wf]`. -/
theorem face_nn7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (W : List CS3) (K : ℚ)
    (wone wf : ℕ) (row : Row) (hwone : W.getD wone [] = one3)
    (hrow : (partsOK sc.supp W [⟨K, 0, (0, 0, 0), (0, 0, 0), wone⟩, ⟨-1, 2, (0, 0, 0), (0, 0, 0), wf⟩] &&
      row == entryRow sc.mom W [⟨K, 0, (0, 0, 0), (0, 0, 0), wone⟩, ⟨-1, 2, (0, 0, 0), (0, 0, 0), wf⟩]) = true)
    (hang : avg (s.samp 2) (polyAt sc s (W.getD wf [])) ≤ K) :
    0 ≤ rval row (ext (yv sc s)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨hok, hr⟩ := hrow
  rw [hr, rval_entryRow (Sx s) Ox (Cx sc s) sc.mom sc.supp _ (momsem7 sc h8 s hs) W _ hok]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [partVal00 sc s W K 0 wone (by norm_num), partVal00 sc s W (-1) 2 wf (by norm_num), hwone]
  rw [avg_congr (s.samp 0) _ (fun _ => (1 : ℝ)) (fun q _ => ev3_one _ _ _), avg_const _ (samp_ne_nil s 0)]
  rw [avg_congr (s.samp 2) _ (polyAt sc s (W.getD wf [])) (fun q _ => by rw [crdG2]; rfl)]
  push_cast
  linarith

/-! ## Convex turns with the hypothesis in actual dots -/

/-- `(1 + u - v - t) · Q(v̂, t̂) + e` for a pair `(a, b)` of link points. -/
noncomputable def turnV (sc : Scheme) (s : Star7) (d : List ((ℕ × ℕ) × ℚ) × ℚ) (a b : V3) : ℝ :=
  (1 + dot3 s.P a - dot3 s.P b - dot3 a b) *
    (d.1.map (fun t => (t.2 : ℝ) * (cheb t.1.1 (nx sc 0 (dot3 s.P b)) * cheb t.1.2 (nx sc 2 (dot3 a b))))).sum + d.2

theorem cvx_psd7' (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n : ℕ) (basis : List K3) (w : ℕ) (d : List ((ℕ × ℕ) × ℚ) × ℚ) (σ : ℚ)
    (hok : blockOK sc.mom sc.supp W cols rows n (.loc 2 basis w) = true)
    (hbasis : ∀ i < n, basis.getD i (0, 0, 0) = (i, 0, 0))
    (hW : W.getD w [] = (uvt sc 0 0 2).cvx d.1 d.2 σ) (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1)
    (hu : ∀ m, |nx sc 0 (dot3 s.P (s.cy m))| ≤ 1)
    (hturn : ∀ m ∈ List.range 7,
      0 ≤ turnV sc s d (s.cy m) (s.cy (m + 1)) + turnV sc s d (s.cy m) (s.cy (m + 7 - 1))) :
    PSDn (matOf rows cols (ext (yv sc s))) n := by
  apply cvx_psd7 sc h8 s hs W cols rows n basis w hok hbasis
  intro m hm
  have hval : ∀ q : V3 × V3, q.1 = s.cy m →
      ev3 (W.getD w []) (crdG sc s 2 q).1 (crdG sc s 2 q).2.1 (crdG sc s 2 q).2.2 =
        turnV sc s d q.1 q.2 * (if σ = 0 then 1 else 1 + σ * nx sc 0 (dot3 s.P (s.cy m))) := by
    intro q hq
    obtain ⟨hu', hv', ht'⟩ := ev3_uvt sc h8 s 2 0 0 le_rfl (by norm_num) rfl rfl q
    rw [hW, ev3_cvx _ _ _ _ _ _ _ hu' hv' ht']
    have hc : crdG sc s 2 q = (nx sc 0 (dot3 s.P q.1), nx sc 0 (dot3 s.P q.2), nx sc 2 (dot3 q.1 q.2)) := by
      simp only [crdG, if_neg (show ¬ (2 : ℕ) < 2 by norm_num)]; rfl
    rw [hc]
    simp only [turnV, hq]
  rw [hval (s.cy m, s.cy (m + 1)) rfl, hval (s.cy m, s.cy (m + 7 - 1)) rfl]
  dsimp only
  have hf : 0 ≤ (if σ = 0 then (1 : ℝ) else 1 + σ * nx sc 0 (dot3 s.P (s.cy m))) := by
    have hb := abs_le.mp (hu m)
    rcases hσ with rfl | rfl | rfl <;> simp <;> linarith
  have := hturn m hm
  nlinarith [mul_nonneg hf this]

/-! ## Box bounds -/

theorem avg_le_of {α : Type*} (L : List α) (hL : L ≠ []) (f : α → ℝ) (c : ℝ) (h : ∀ q ∈ L, f q ≤ c) :
    avg L f ≤ c := by
  have hl : (0 : ℝ) < L.length := by exact_mod_cast List.length_pos_iff.mpr hL
  have hs : (L.map f).sum ≤ (L.map (fun _ => c)).sum := List.sum_le_sum h
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at hs
  unfold avg
  rw [div_le_iff₀ hl]
  linarith

theorem abs_avg_le {α : Type*} (L : List α) (hL : L ≠ []) (f : α → ℝ) (c : ℝ) (h : ∀ q ∈ L, |f q| ≤ c) :
    |avg L f| ≤ c := by
  rw [abs_le]
  constructor
  · have h1 : avg L (fun q => (-1) * f q) ≤ c :=
      avg_le_of L hL _ c (fun q hq => by have := abs_le.mp (h q hq); linarith)
    rw [avg_mul] at h1
    linarith
  · exact avg_le_of L hL f c (fun q hq => (abs_le.mp (h q hq)).2)

theorem m3_abs_le (k : K3) (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |m3 k x y z| ≤ 1 := by
  unfold m3
  rw [abs_mul, abs_mul]
  have h1 := cheb_abs_le x hx k.1
  have h2 := cheb_abs_le y hy k.2.1
  have h3 := cheb_abs_le z hz k.2.2
  have hab : |cheb k.1 x| * |cheb k.2.1 y| ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (cheb k.2.1 y)), abs_nonneg (cheb k.1 x)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg (cheb k.2.2 z)), abs_nonneg (cheb k.2.2 z),
    mul_nonneg (abs_nonneg (cheb k.1 x)) (abs_nonneg (cheb k.2.1 y))]

theorem div7 (sc : Scheme) (j : ℕ) (hj : j < 7 * sc.BLK) : j / sc.BLK < 7 := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm]; exact hj

theorem box7 (sc : Scheme) (h8 : SC7 sc) (s : Star7) (hs : Good7 s) (limT : ℚ) (hlim1 : 1 ≤ limT)
    (hw : ∀ g < 7, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
      1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT)
    (hsh : ∀ g < 7, ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1)
    (hcrd : ∀ g < 7, ∀ q ∈ s.samp g, |(crdG sc s g q).1| ≤ 1 ∧ |(crdG sc s g q).2.1| ≤ 1 ∧ |(crdG sc s g q).2.2| ≤ 1) :
    ∀ j < 7 * sc.BLK, |yv sc s j| ≤ (((if j % sc.BLK ≤ sc.A then limT else 1 : ℚ)) : ℝ) := by
  intro j hj
  have hg : j / sc.BLK < 7 := div7 sc j hj
  have hT1 : (1 : ℝ) ≤ limT := by exact_mod_cast hlim1
  unfold yv
  rw [if_pos hg]
  by_cases hA : j % sc.BLK ≤ sc.A
  · simp only [if_pos hA]
    by_cases h1 : j % sc.BLK = 1
    · simp only [if_pos h1, abs_zero]; linarith
    · simp only [if_neg h1]
      apply abs_avg_le _ (samp_ne_nil s _)
      intro q hq
      obtain ⟨hw0, hd, hT⟩ := hw _ hg
      have hsq := abs_le.mp (hsh _ hg q hq)
      have hpos := chd_pos q.1 q.2 (hs _ hg q hq)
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
      have hc := cheb_abs_le _ (hsh _ hg q hq) (j % sc.BLK)
      calc |cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2)| / chd q.1 q.2 ≤ 1 / chd q.1 q.2 := by
            rw [div_le_div_iff_of_pos_right hpos]; exact hc
        _ ≤ 1 / (((sc.cst (j / sc.BLK)).2.2.1 : ℝ) - (sc.cst (j / sc.BLK)).2.2.2) :=
            one_div_le_one_div_of_le hd' hchd
        _ ≤ limT := hT'
  · simp only [if_neg hA]
    push_cast
    apply abs_avg_le _ (samp_ne_nil s _)
    intro q hq
    obtain ⟨a, b, c⟩ := hcrd _ hg q hq
    exact m3_abs_le _ _ _ _ a b c

/-! ## Objective and box lists -/

def objL (sc : Scheme) (cnt : List ℚ) : List ℚ :=
  (List.range (7 * sc.BLK)).map (fun j => if j % sc.BLK = 0 then cnt.getD (j / sc.BLK) 0 else 0)
def limL (sc : Scheme) (limT : ℚ) : List ℚ :=
  (List.range (7 * sc.BLK)).map (fun j => if j % sc.BLK ≤ sc.A then limT else 1)

theorem getD_map_range (N : ℕ) (f : ℕ → ℚ) (j : ℕ) (hj : j < N) : ((List.range N).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem objL_len (sc : Scheme) (cnt : List ℚ) : (objL sc cnt).length = 7 * sc.BLK := by simp [objL]

theorem sum_range_mul7 (B : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (7 * B), f j = ∑ g ∈ range 7, ∑ r ∈ range B, f (g * B + r) := by
  have : ∀ a, ∑ j ∈ range (a * B), f j = ∑ g ∈ range a, ∑ r ∈ range B, f (g * B + r) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  exact this 7

theorem idx_lt (B g r : ℕ) (hg : g < 7) (hr : r < B) : g * B + r < 7 * B := by
  calc g * B + r < g * B + B := by omega
    _ = (g + 1) * B := by ring
    _ ≤ 7 * B := Nat.mul_le_mul_right _ (by omega)

theorem obj_eval (sc : Scheme) (cnt : List ℚ) (y : ℕ → ℝ) :
    lev (objL sc cnt) y 0 = ∑ g ∈ range 7, (cnt.getD g 0 : ℝ) * y (g * sc.BLK) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  rw [Thomson.DualCert.lev_eq_sum, objL_len, sum_range_mul7]
  apply Finset.sum_congr rfl; intro g hg
  have hg8 := Finset.mem_range.mp hg
  rw [Finset.sum_eq_single 0]
  · rw [objL, getD_map_range _ _ _ (idx_lt _ _ _ hg8 hB)]
    simp [Nat.mul_div_cancel _ hB]
  · intro r hr hr0
    have hr' := Finset.mem_range.mp hr
    rw [objL, getD_map_range _ _ _ (idx_lt _ _ _ hg8 hr')]
    have : (g * sc.BLK + r) % sc.BLK = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
    simp [this, hr0]
  · intro h; exact absurd (Finset.mem_range.mpr hB) h

theorem yv_T0 (sc : Scheme) (s : Star7) (g : ℕ) (hg : g < 7) :
    yv sc s (g * sc.BLK) = avg (s.samp g) (fun q => 1 / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have e1 : g * sc.BLK / sc.BLK = g := Nat.mul_div_cancel _ hB
  have e2 : g * sc.BLK % sc.BLK = 0 := by simp
  unfold yv
  rw [e1, e2, if_pos hg, if_pos (Nat.zero_le _), if_neg (show ¬ (0 : ℕ) = 1 by norm_num)]
  apply avg_congr; intro q _; rw [cheb_zero]

/-! ## Block lists, matrices, frames -/

def genP (n : ℕ) (f : ℕ → ℕ → List Part) : List (List (List Part)) :=
  (List.range n).map (fun j => (List.range (j + 1)).map (fun i => f i j))

theorem genP_get (n : ℕ) (f : ℕ → ℕ → List Part) (j i : ℕ) (hj : j < n) (hi : i ≤ j) :
    ((genP n f).getD j []).getD i [] = f i j := by
  simp [genP, List.getD_eq_getElem?_getD, hj, Nat.lt_succ_of_le hi]

theorem Mf_loc (b : PB) (x : ℕ → ℝ) : Mf b (loc b x) = matOf b.rows b.cols x := by
  funext i j; rfl

theorem allPSD_cons {y : ℕ → ℝ} {b : PB} {l : List PB} (h : PSDn (Mf b (loc b y)) b.n)
    (hl : ∀ b ∈ l, PSDn (Mf b (loc b y)) b.n) : ∀ b' ∈ b :: l, PSDn (Mf b' (loc b' y)) b'.n :=
  List.forall_mem_cons.mpr ⟨h, hl⟩

theorem exists_frame (P : V3) (hP : dot3 P P = 1) : ∃ A : V3, dot3 A A = 1 ∧ 0 < 1 - dot3 P A ^ 2 := by
  have hs : P 0 * P 0 + P 1 * P 1 + P 2 * P 2 = 1 := by simpa [dot3, Fin.sum_univ_three] using hP
  by_cases h0 : P 0 * P 0 < 1
  · refine ⟨fun k => if k = 0 then 1 else 0, ?_, ?_⟩
    · simp [dot3, Fin.sum_univ_three]
    · have hd : dot3 P (fun k => if k = 0 then 1 else 0) = P 0 := by simp [dot3, Fin.sum_univ_three]
      rw [hd]; nlinarith
  · refine ⟨fun k => if k = 1 then 1 else 0, ?_, ?_⟩
    · simp [dot3, Fin.sum_univ_three]
    · have hd : dot3 P (fun k => if k = 1 then 1 else 0) = P 1 := by simp [dot3, Fin.sum_univ_three]
      rw [hd]; nlinarith [mul_self_nonneg (P 1), mul_self_nonneg (P 2)]

/-! ## Geometric hypotheses of the degree-7 star -/

/-- Face-height value of an `s1` sample. -/
noncomputable def faceV (s : Star7) (c2 : ℚ) (q : V3 × V3) : ℝ :=
  (1 + 2 * dot3 s.P q.1 * dot3 s.P q.2 * dot3 q.1 q.2 - dot3 s.P q.1 ^ 2 - dot3 s.P q.2 ^ 2 - dot3 q.1 q.2 ^ 2) -
    c2 * (4 * (1 - dot3 s.P q.1) * (1 - dot3 s.P q.2) - (1 - dot3 s.P q.1 - dot3 s.P q.2 + dot3 q.1 q.2) ^ 2)

structure Hyp7 (sc : Scheme) (s : Star7) (c2 : ℚ) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (FP : CS3) (K : ℚ) : Prop where
  good : Good7 s
  uP : dot3 s.P s.P = 1
  uC : ∀ m, dot3 (s.cy m) (s.cy m) = 1
  uO : ∀ j, dot3 (s.o j) (s.o j) = 1
  sh : ∀ g < 7, ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1
  crd : ∀ g < 7, ∀ q ∈ s.samp g, |(crdG sc s g q).1| ≤ 1 ∧ |(crdG sc s g q).2.1| ≤ 1 ∧ |(crdG sc s g q).2.2| ≤ 1
  uC1 : ∀ m, |nx sc 0 (dot3 s.P (s.cy m))| ≤ 1
  face : ∀ q ∈ s.samp 2, 0 ≤ faceV s c2 q
  turn : ∀ i < cvxD.length, ∀ m ∈ List.range 7,
    0 ≤ turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 1)) +
      turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 7 - 1))
  ang : avg (s.samp 2) (polyAt sc s FP) ≤ K

/-- Star energy in sample form: `Σ_g count_g · avg_g (1/chord)`. -/
noncomputable def starE (s : Star7) (cnt : List ℚ) : ℝ :=
  ∑ g ∈ range 7, (cnt.getD g 0 : ℝ) * avg (s.samp g) (fun q => 1 / chd q.1 q.2)

theorem obj_star (sc : Scheme) (s : Star7) (cnt : List ℚ) :
    lev (objL sc cnt) (yv sc s) 0 = starE s cnt := by
  rw [obj_eval]
  unfold starE
  apply Finset.sum_congr rfl; intro g hg
  rw [yv_T0 sc s g (Finset.mem_range.mp hg)]

end Thomson.StarInst7

/-! # The star instance, part 7 (degree 7): sample ranges from dot ranges

Claude, 2026-12-11. The range hypotheses of `Hyp7` (`|ŝ| ≤ 1`, coordinates in `[-1, 1]`) follow from one
geometric input: every dot of a type lies in the rational interval `[c - r, c + r]` of that type (the
type's own dot for chords, the group intervals for the spoke dots of mixed types). The chord interval
`[wc - wr, wc + wr]` encloses the chords of the dot interval (kernel-checked facts `RngData`). -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

/-- `t` lies in the dot interval of type `g`. -/
def inR (sc : Scheme) (g : ℕ) (t : ℝ) : Prop := ((sc.cst g).1 : ℝ) - (sc.cst g).2.1 ≤ t ∧ t ≤ ((sc.cst g).1 : ℝ) + (sc.cst g).2.1

/-- Facts on the normalisation constants (decidable; checked by `decide` on the data). -/
def rngOK (sc : Scheme) (g : ℕ) : Prop :=
  0 < (sc.cst g).2.1 ∧ 0 < (sc.cst g).2.2.2 ∧ 0 ≤ (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
  (sc.cst g).1 + (sc.cst g).2.1 ≤ 1 ∧
  ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * ((sc.cst g).1 + (sc.cst g).2.1) ∧
  2 - 2 * ((sc.cst g).1 - (sc.cst g).2.1) ≤ ((sc.cst g).2.2.1 + (sc.cst g).2.2.2) ^ 2

theorem nx_abs (sc : Scheme) (g : ℕ) (t : ℝ) (hr : 0 < (sc.cst g).2.1) (h : inR sc g t) : |nx sc g t| ≤ 1 := by
  have hr' : (0 : ℝ) < (sc.cst g).2.1 := by exact_mod_cast hr
  unfold nx
  rw [abs_div, abs_of_pos hr', div_le_one hr', abs_le]
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

theorem sh_abs (sc : Scheme) (g : ℕ) (a b : V3) (hd : rngOK sc g) (h : inR sc g (dot3 a b)) :
    |sh sc g a b| ≤ 1 := by
  obtain ⟨hr, hw, hd0, hc1, hlo, hhi⟩ := hd
  obtain ⟨h1, h2⟩ := h
  have hw' : (0 : ℝ) < (sc.cst g).2.2.2 := by exact_mod_cast hw
  have hd0' : (0 : ℝ) ≤ ((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2 := by
    have : ((0 : ℚ) : ℝ) ≤ (((sc.cst g).2.2.1 - (sc.cst g).2.2.2 : ℚ) : ℝ) := by exact_mod_cast hd0
    push_cast at this; exact this
  have hc1' : ((sc.cst g).1 : ℝ) + (sc.cst g).2.1 ≤ 1 := by
    have : (((sc.cst g).1 + (sc.cst g).2.1 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hc1
    push_cast at this; exact this
  have hlo' : (((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2) ^ 2 ≤ 2 - 2 * (((sc.cst g).1 : ℝ) + (sc.cst g).2.1) := by
    have : (((((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ^ 2 : ℚ)) : ℝ) ≤ (((2 - 2 * ((sc.cst g).1 + (sc.cst g).2.1) : ℚ)) : ℝ) := by
      exact_mod_cast hlo
    push_cast at this; exact this
  have hhi' : 2 - 2 * (((sc.cst g).1 : ℝ) - (sc.cst g).2.1) ≤ (((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2) ^ 2 := by
    have : (((2 - 2 * ((sc.cst g).1 - (sc.cst g).2.1) : ℚ)) : ℝ) ≤ (((((sc.cst g).2.2.1 + (sc.cst g).2.2.2) ^ 2 : ℚ)) : ℝ) := by
      exact_mod_cast hhi
    push_cast at this; exact this
  have hdot1 : dot3 a b ≤ 1 := by linarith
  have hc2 := chd_sq a b hdot1
  have hc0 : 0 ≤ chd a b := Real.sqrt_nonneg _
  have e := sh_chd sc g (ne_of_gt hw) a b
  have hlow : ((sc.cst g).2.2.1 : ℝ) - (sc.cst g).2.2.2 ≤ chd a b := by
    by_contra hc
    push_neg at hc
    have := mul_self_lt_mul_self hc0 hc
    nlinarith
  have hup : chd a b ≤ ((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2 := by
    by_contra hc
    push_neg at hc
    have h0 : (0 : ℝ) ≤ ((sc.cst g).2.2.1 : ℝ) + (sc.cst g).2.2.2 := by linarith
    have := mul_self_lt_mul_self h0 hc
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## Degree-7 samples -/

theorem cy_mod (s : Star7) (m : ℕ) : s.cy m = s.cy (m % 7) := by
  simp [Star7.cy, m7, Nat.mod_mod]

theorem sC_mem (s : Star7) (m : ℕ) : (s.P, s.cy m) ∈ s.samp 0 := by
  rw [cy_mod]
  show (s.P, s.cy (m % 7)) ∈ s.sC
  simp only [Star7.sC, List.mem_map, List.mem_range]
  exact ⟨m % 7, Nat.mod_lt _ (by norm_num), rfl⟩

/-- Dot ranges of a degree-7 star: the pair dot of every sample lies in its type's interval, and for a
mixed type the two spoke dots lie in the intervals of the two groups. -/
def Rng7 (sc : Scheme) (s : Star7) : Prop :=
  ∀ g < 7, ∀ q ∈ s.samp g, inR sc g (dot3 q.1 q.2) ∧
    (2 ≤ g → inR sc (paL.getD g 0) (dot3 s.P q.1) ∧ inR sc (pbL.getD g 0) (dot3 s.P q.2))

theorem rng_sh (sc : Scheme) (s : Star7) (hd : ∀ g < 7, rngOK sc g) (h : Rng7 sc s) :
    ∀ g < 7, ∀ q ∈ s.samp g, |sh sc g q.1 q.2| ≤ 1 :=
  fun g hg q hq => sh_abs sc g q.1 q.2 (hd g hg) (h g hg q hq).1

theorem rng_crd (sc : Scheme) (s : Star7) (hd : ∀ g < 7, rngOK sc g) (h : Rng7 sc s) :
    ∀ g < 7, ∀ q ∈ s.samp g, |(crdG sc s g q).1| ≤ 1 ∧ |(crdG sc s g q).2.1| ≤ 1 ∧ |(crdG sc s g q).2.2| ≤ 1 := by
  intro g hg q hq
  obtain ⟨h0, h2⟩ := h g hg q hq
  by_cases hG : g < 2
  · simp only [crdG, if_pos hG, abs_zero, zero_le_one, and_true]
    exact nx_abs sc g _ (hd g hg).1 h0
  · obtain ⟨ha, hb⟩ := h2 (by omega)
    have hpa : paL.getD g 0 < 7 := by interval_cases g <;> decide
    have hpb : pbL.getD g 0 < 7 := by interval_cases g <;> decide
    simp only [crdG, if_neg hG]
    exact ⟨nx_abs sc _ _ (hd _ hpa).1 ha, nx_abs sc _ _ (hd _ hpb).1 hb, nx_abs sc g _ (hd g hg).1 h0⟩

theorem rng_uC1 (sc : Scheme) (s : Star7) (hd : ∀ g < 7, rngOK sc g) (h : Rng7 sc s) :
    ∀ m, |nx sc 0 (dot3 s.P (s.cy m))| ≤ 1 :=
  fun m => nx_abs sc 0 _ (hd 0 (by norm_num)).1 (h 0 (by norm_num) _ (sC_mem s m)).1

/-- The geometric hypotheses with the ranges given as dot intervals. -/
structure Geo7 (sc : Scheme) (s : Star7) (c2 : ℚ) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (FP : CS3) (K : ℚ) : Prop where
  good : Good7 s
  uP : dot3 s.P s.P = 1
  uC : ∀ m, dot3 (s.cy m) (s.cy m) = 1
  uO : ∀ j, dot3 (s.o j) (s.o j) = 1
  rng : Rng7 sc s
  face : ∀ q ∈ s.samp 2, 0 ≤ faceV s c2 q
  turn : ∀ i < cvxD.length, ∀ m ∈ List.range 7,
    0 ≤ turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 1)) +
      turnV sc s (cvxD.getD i ([], 0)) (s.cy m) (s.cy (m + 7 - 1))
  ang : avg (s.samp 2) (polyAt sc s FP) ≤ K

theorem hyp_of_geo (sc : Scheme) (s : Star7) (c2 : ℚ) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (FP : CS3) (K : ℚ) (hd : ∀ g < 7, rngOK sc g) (h : Geo7 sc s c2 cvxD FP K) :
    Hyp7 sc s c2 cvxD FP K :=
  ⟨h.good, h.uP, h.uC, h.uO, rng_sh sc s hd h.rng, rng_crd sc s hd h.rng, rng_uC1 sc s hd h.rng, h.face, h.turn, h.ang⟩

end Thomson.StarInst7

/-! # The star instance, part 9 (degree 7): the star energy is the pair energy of the eleven points

Claude, 2026-12-11. `starE s cnt7 = Σ_{i<j} 1/|x_i - x_j|` over the list `P, c 0 … c 6, o 0, o 1, o 2`
(chord `chd a b = √(2 - 2 a·b)`). -/

namespace Thomson.StarInst7
open Thomson.Sem Thomson.Star Thomson.StarInst Finset

/-- Sum of `1/chord` over the unordered pairs of a list. -/
noncomputable def pairE : List V3 → ℝ
  | [] => 0
  | a :: L => (L.map (fun b => 1 / chd a b)).sum + pairE L

def pts7 (s : Star7) : List V3 :=
  [s.P, s.cy 0, s.cy 1, s.cy 2, s.cy 3, s.cy 4, s.cy 5, s.cy 6, s.o 0, s.o 1, s.o 2]

def cnt7 : List ℚ := [7, 3, 7, 7, 7, 21, 3]

theorem starE_pairs (s : Star7) : starE s cnt7 = pairE (pts7 s) := by
  simp only [starE, pairE, pts7, cnt7, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, samp_eq]
  norm_num [Star7.sC, Star7.sO, Star7.sS, Star7.sCO, Star7.sOO, avg, range7, Star7.cy, m7]
  simp only [chd, dot3, Fin.sum_univ_three]
  ring_nf

end Thomson.StarInst7


/-! # Geometry of a supporting face (pure algebra; degree-7 copy)

Claude, 2026-12-11. For three unit vectors `P, a, b` on a plane `n·x = h` (`n` a unit normal), the Gram
determinant equals `h² ·` (squared cross product of the edges): `det = h² · area`, with
`det = 1 + 2uvt - u² - v² - t²`, `area = 4(1-u)(1-v) - (1-u-v+t)²` (`u = P·a`, `v = P·b`, `t = a·b`).
Hence a face whose plane height is at least `√c2` satisfies the face-height row `det - c2·area ≥ 0`.
The edge identities are those of `Thomson.Frame3D.gram_height_scalar` (Angle78_final). -/

namespace Thomson.StarInst
open Finset

theorem face_height_scalar (P0 P1 P2 a0 a1 a2 b0 b1 b2 n0 n1 n2 : ℝ)
    (hP : P0 * P0 + P1 * P1 + P2 * P2 = 1) (ha : a0 * a0 + a1 * a1 + a2 * a2 = 1) (hb : b0 * b0 + b1 * b1 + b2 * b2 = 1)
    (hn : n0 * n0 + n1 * n1 + n2 * n2 = 1)
    (hna : n0 * a0 + n1 * a1 + n2 * a2 = n0 * P0 + n1 * P1 + n2 * P2) (hnb : n0 * b0 + n1 * b1 + n2 * b2 = n0 * P0 + n1 * P1 + n2 * P2) :
    1 + 2 * (P0 * a0 + P1 * a1 + P2 * a2) * (P0 * b0 + P1 * b1 + P2 * b2) * (a0 * b0 + a1 * b1 + a2 * b2) - (P0 * a0 + P1 * a1 + P2 * a2) ^ 2 - (P0 * b0 + P1 * b1 + P2 * b2) ^ 2 - (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 =
      (n0 * P0 + n1 * P1 + n2 * P2) ^ 2 * (4 * (1 - (P0 * a0 + P1 * a1 + P2 * a2)) * (1 - (P0 * b0 + P1 * b1 + P2 * b2)) - (1 - (P0 * a0 + P1 * a1 + P2 * a2) - (P0 * b0 + P1 * b1 + P2 * b2) + (a0 * b0 + a1 * b1 + a2 * b2)) ^ 2) ∧
    0 ≤ 4 * (1 - (P0 * a0 + P1 * a1 + P2 * a2)) * (1 - (P0 * b0 + P1 * b1 + P2 * b2)) - (1 - (P0 * a0 + P1 * a1 + P2 * a2) - (P0 * b0 + P1 * b1 + P2 * b2) + (a0 * b0 + a1 * b1 + a2 * b2)) ^ 2 := by
  have hN0 : (-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2) = n0*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (-P1*a2 + P1*b2 + P2*a1 - P2*b1 - a1*b2 + a2*b1) * hn + (P1*n2 - P2*n1 - b1*n2 + b2*n1) * hna + (-P1*n2 + P2*n1 + a1*n2 - a2*n1) * hnb
  have hN1 : -(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2) = n1*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (P0*a2 - P0*b2 - P2*a0 + P2*b0 + a0*b2 - a2*b0) * hn + (-P0*n2 + P2*n0 + b0*n2 - b2*n0) * hna + (P0*n2 - P2*n0 - a0*n2 + a2*n0) * hnb
  have hN2 : (-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1) = n2*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (-P0*a1 + P0*b1 + P1*a0 - P1*b0 - a0*b1 + a1*b0) * hn + (P0*n1 - P1*n0 - b0*n1 + b1*n0) * hna + (-P0*n1 + P1*n0 + a0*n1 - a1*n0) * hnb
  have hDk : P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0) = (P0*n0 + P1*n1 + P2*n2)*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (P0) * hN0 + (P1) * hN1 + (P2) * hN2
  have hNN : ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 + ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 = (n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1)))^2 := by linear_combination (P0*a1*n0*n2 - P0*a2*n0*n1 - P0*b1*n0*n2 + P0*b2*n0*n1 - P1*a0*n0*n2 + P1*a2*n0^2 + P1*a2 + P1*b0*n0*n2 - P1*b2*n0^2 - P1*b2 + P2*a0*n0*n1 - P2*a1*n0^2 - P2*a1 - P2*b0*n0*n1 + P2*b1*n0^2 + P2*b1 + a0*b1*n0*n2 - a0*b2*n0*n1 - a1*b0*n0*n2 + a1*b2*n0^2 + a1*b2 + a2*b0*n0*n1 - a2*b1*n0^2 - a2*b1) * hN0 + (P0*a1*n1*n2 - P0*a2*n1^2 - P0*a2 - P0*b1*n1*n2 + P0*b2*n1^2 + P0*b2 - P1*a0*n1*n2 + P1*a2*n0*n1 + P1*b0*n1*n2 - P1*b2*n0*n1 + P2*a0*n1^2 + P2*a0 - P2*a1*n0*n1 - P2*b0*n1^2 - P2*b0 + P2*b1*n0*n1 + a0*b1*n1*n2 - a0*b2*n1^2 - a0*b2 - a1*b0*n1*n2 + a1*b2*n0*n1 + a2*b0*n1^2 + a2*b0 - a2*b1*n0*n1) * hN1 + (P0*a1*n2^2 + P0*a1 - P0*a2*n1*n2 - P0*b1*n2^2 - P0*b1 + P0*b2*n1*n2 - P1*a0*n2^2 - P1*a0 + P1*a2*n0*n2 + P1*b0*n2^2 + P1*b0 - P1*b2*n0*n2 + P2*a0*n1*n2 - P2*a1*n0*n2 - P2*b0*n1*n2 + P2*b1*n0*n2 + a0*b1*n2^2 + a0*b1 - a0*b2*n1*n2 - a1*b0*n2^2 - a1*b0 + a1*b2*n0*n2 + a2*b0*n1*n2 - a2*b1*n0*n2) * hN2 + (P0^2*a1^2*n2^2 - 2*P0^2*a1*a2*n1*n2 - 2*P0^2*a1*b1*n2^2 + 2*P0^2*a1*b2*n1*n2 + P0^2*a2^2*n1^2 + 2*P0^2*a2*b1*n1*n2 - 2*P0^2*a2*b2*n1^2 + P0^2*b1^2*n2^2 - 2*P0^2*b1*b2*n1*n2 + P0^2*b2^2*n1^2 - 2*P0*P1*a0*a1*n2^2 + 2*P0*P1*a0*a2*n1*n2 + 2*P0*P1*a0*b1*n2^2 - 2*P0*P1*a0*b2*n1*n2 + 2*P0*P1*a1*a2*n0*n2 + 2*P0*P1*a1*b0*n2^2 - 2*P0*P1*a1*b2*n0*n2 - 2*P0*P1*a2^2*n0*n1 - 2*P0*P1*a2*b0*n1*n2 - 2*P0*P1*a2*b1*n0*n2 + 4*P0*P1*a2*b2*n0*n1 - 2*P0*P1*b0*b1*n2^2 + 2*P0*P1*b0*b2*n1*n2 + 2*P0*P1*b1*b2*n0*n2 - 2*P0*P1*b2^2*n0*n1 + 2*P0*P2*a0*a1*n1*n2 - 2*P0*P2*a0*a2*n1^2 - 2*P0*P2*a0*b1*n1*n2 + 2*P0*P2*a0*b2*n1^2 - 2*P0*P2*a1^2*n0*n2 + 2*P0*P2*a1*a2*n0*n1 - 2*P0*P2*a1*b0*n1*n2 + 4*P0*P2*a1*b1*n0*n2 - 2*P0*P2*a1*b2*n0*n1 + 2*P0*P2*a2*b0*n1^2 - 2*P0*P2*a2*b1*n0*n1 + 2*P0*P2*b0*b1*n1*n2 - 2*P0*P2*b0*b2*n1^2 - 2*P0*P2*b1^2*n0*n2 + 2*P0*P2*b1*b2*n0*n1 + 2*P0*a0*a1*b1*n2^2 - 2*P0*a0*a1*b2*n1*n2 - 2*P0*a0*a2*b1*n1*n2 + 2*P0*a0*a2*b2*n1^2 - 2*P0*a0*b1^2*n2^2 + 4*P0*a0*b1*b2*n1*n2 - 2*P0*a0*b2^2*n1^2 - 2*P0*a1^2*b0*n2^2 + 2*P0*a1^2*b2*n0*n2 + 4*P0*a1*a2*b0*n1*n2 - 2*P0*a1*a2*b1*n0*n2 - 2*P0*a1*a2*b2*n0*n1 + 2*P0*a1*b0*b1*n2^2 - 2*P0*a1*b0*b2*n1*n2 - 2*P0*a1*b1*b2*n0*n2 + 2*P0*a1*b2^2*n0*n1 - 2*P0*a2^2*b0*n1^2 + 2*P0*a2^2*b1*n0*n1 - 2*P0*a2*b0*b1*n1*n2 + 2*P0*a2*b0*b2*n1^2 + 2*P0*a2*b1^2*n0*n2 - 2*P0*a2*b1*b2*n0*n1 + P1^2*a0^2*n2^2 - 2*P1^2*a0*a2*n0*n2 - 2*P1^2*a0*b0*n2^2 + 2*P1^2*a0*b2*n0*n2 + P1^2*a2^2*n0^2 + 2*P1^2*a2*b0*n0*n2 - 2*P1^2*a2*b2*n0^2 + P1^2*b0^2*n2^2 - 2*P1^2*b0*b2*n0*n2 + P1^2*b2^2*n0^2 - 2*P1*P2*a0^2*n1*n2 + 2*P1*P2*a0*a1*n0*n2 + 2*P1*P2*a0*a2*n0*n1 + 4*P1*P2*a0*b0*n1*n2 - 2*P1*P2*a0*b1*n0*n2 - 2*P1*P2*a0*b2*n0*n1 - 2*P1*P2*a1*a2*n0^2 - 2*P1*P2*a1*b0*n0*n2 + 2*P1*P2*a1*b2*n0^2 - 2*P1*P2*a2*b0*n0*n1 + 2*P1*P2*a2*b1*n0^2 - 2*P1*P2*b0^2*n1*n2 + 2*P1*P2*b0*b1*n0*n2 + 2*P1*P2*b0*b2*n0*n1 - 2*P1*P2*b1*b2*n0^2 - 2*P1*a0^2*b1*n2^2 + 2*P1*a0^2*b2*n1*n2 + 2*P1*a0*a1*b0*n2^2 - 2*P1*a0*a1*b2*n0*n2 - 2*P1*a0*a2*b0*n1*n2 + 4*P1*a0*a2*b1*n0*n2 - 2*P1*a0*a2*b2*n0*n1 + 2*P1*a0*b0*b1*n2^2 - 2*P1*a0*b0*b2*n1*n2 - 2*P1*a0*b1*b2*n0*n2 + 2*P1*a0*b2^2*n0*n1 - 2*P1*a1*a2*b0*n0*n2 + 2*P1*a1*a2*b2*n0^2 - 2*P1*a1*b0^2*n2^2 + 4*P1*a1*b0*b2*n0*n2 - 2*P1*a1*b2^2*n0^2 + 2*P1*a2^2*b0*n0*n1 - 2*P1*a2^2*b1*n0^2 + 2*P1*a2*b0^2*n1*n2 - 2*P1*a2*b0*b1*n0*n2 - 2*P1*a2*b0*b2*n0*n1 + 2*P1*a2*b1*b2*n0^2 + P2^2*a0^2*n1^2 - 2*P2^2*a0*a1*n0*n1 - 2*P2^2*a0*b0*n1^2 + 2*P2^2*a0*b1*n0*n1 + P2^2*a1^2*n0^2 + 2*P2^2*a1*b0*n0*n1 - 2*P2^2*a1*b1*n0^2 + P2^2*b0^2*n1^2 - 2*P2^2*b0*b1*n0*n1 + P2^2*b1^2*n0^2 + 2*P2*a0^2*b1*n1*n2 - 2*P2*a0^2*b2*n1^2 - 2*P2*a0*a1*b0*n1*n2 - 2*P2*a0*a1*b1*n0*n2 + 4*P2*a0*a1*b2*n0*n1 + 2*P2*a0*a2*b0*n1^2 - 2*P2*a0*a2*b1*n0*n1 - 2*P2*a0*b0*b1*n1*n2 + 2*P2*a0*b0*b2*n1^2 + 2*P2*a0*b1^2*n0*n2 - 2*P2*a0*b1*b2*n0*n1 + 2*P2*a1^2*b0*n0*n2 - 2*P2*a1^2*b2*n0^2 - 2*P2*a1*a2*b0*n0*n1 + 2*P2*a1*a2*b1*n0^2 + 2*P2*a1*b0^2*n1*n2 - 2*P2*a1*b0*b1*n0*n2 - 2*P2*a1*b0*b2*n0*n1 + 2*P2*a1*b1*b2*n0^2 - 2*P2*a2*b0^2*n1^2 + 4*P2*a2*b0*b1*n0*n1 - 2*P2*a2*b1^2*n0^2 + a0^2*b1^2*n2^2 - 2*a0^2*b1*b2*n1*n2 + a0^2*b2^2*n1^2 - 2*a0*a1*b0*b1*n2^2 + 2*a0*a1*b0*b2*n1*n2 + 2*a0*a1*b1*b2*n0*n2 - 2*a0*a1*b2^2*n0*n1 + 2*a0*a2*b0*b1*n1*n2 - 2*a0*a2*b0*b2*n1^2 - 2*a0*a2*b1^2*n0*n2 + 2*a0*a2*b1*b2*n0*n1 + a1^2*b0^2*n2^2 - 2*a1^2*b0*b2*n0*n2 + a1^2*b2^2*n0^2 - 2*a1*a2*b0^2*n1*n2 + 2*a1*a2*b0*b1*n0*n2 + 2*a1*a2*b0*b2*n0*n1 - 2*a1*a2*b1*b2*n0^2 + a2^2*b0^2*n1^2 - 2*a2^2*b0*b1*n0*n1 + a2^2*b1^2*n0^2) * hn
  have hLag : ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 + ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 = (-4*P0*a0 - 4*P1*a1 - 4*P2*a2 + 4)*(-P0*b0 - P1*b1 - P2*b2 + 1) - (-P0*a0 - P0*b0 - P1*a1 - P1*b1 - P2*a2 - P2*b2 + a0*b0 + a1*b1 + a2*b2 + 1)^2 := by linear_combination (a0^2 - 2*a0*b0 + a1^2 - 2*a1*b1 + a2^2 - 2*a2*b2 + b0^2 + b1^2 + b2^2) * hP + (-2*P0*b0 - 2*P1*b1 - 2*P2*b2 + b0^2 + b1^2 + b2^2 + 1) * ha + (-2*P0*a0 - 2*P1*a1 - 2*P2*a2 + 2) * hb
  have hGram : (P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0)) ^ 2 = -(P0*a0 + P1*a1 + P2*a2)^2 + (2*P0*a0 + 2*P1*a1 + 2*P2*a2)*(P0*b0 + P1*b1 + P2*b2)*(a0*b0 + a1*b1 + a2*b2) - (P0*b0 + P1*b1 + P2*b2)^2 - (a0*b0 + a1*b1 + a2*b2)^2 + 1 := by linear_combination (-2*a0^2*b0^2 + a0^2 - 2*a0*a1*b0*b1 - 2*a0*a2*b0*b2 + a1^2*b2^2 - 2*a1*a2*b1*b2 + a2^2*b1^2 + b0^2) * hP + (-2*P0*P1*b0*b1 - 2*P0*P2*b0*b2 + 2*P1^2*b0^2 + P1^2*b2^2 - P1^2 - 2*P1*P2*b1*b2 + 2*P2^2*b0^2 + P2^2*b1^2 - P2^2 - b0^2 + 1) * ha + (-2*P0*P1*a0*a1 - 2*P0*P2*a0*a2 - 2*P1^2*a1^2 - P1^2*a2^2 + P1^2 - 2*P1*P2*a1*a2 - P2^2*a1^2 - 2*P2^2*a2^2 + P2^2 + a1^2 + a2^2) * hb
  constructor
  · linear_combination (-1) * hGram + ((P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0)) + (P0*n0 + P1*n1 + P2*n2) * (n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1)))) * hDk + (-(P0*n0 + P1*n1 + P2*n2) ^ 2) * hNN + ((P0*n0 + P1*n1 + P2*n2) ^ 2) * hLag
  · have e : 4 * (1 - (P0 * a0 + P1 * a1 + P2 * a2)) * (1 - (P0 * b0 + P1 * b1 + P2 * b2)) - (1 - (P0 * a0 + P1 * a1 + P2 * a2) - (P0 * b0 + P1 * b1 + P2 * b2) + (a0 * b0 + a1 * b1 + a2 * b2)) ^ 2 =
        ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 +
          ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 := by linear_combination (-1) * hLag
    rw [e]; positivity

theorem face_height (P a b n : V3) (hP : dot3 P P = 1) (ha : dot3 a a = 1) (hb : dot3 b b = 1) (hn : dot3 n n = 1)
    (hna : dot3 n a = dot3 n P) (hnb : dot3 n b = dot3 n P) :
    1 + 2 * dot3 P a * dot3 P b * dot3 a b - dot3 P a ^ 2 - dot3 P b ^ 2 - dot3 a b ^ 2 =
      dot3 n P ^ 2 * (4 * (1 - dot3 P a) * (1 - dot3 P b) - (1 - dot3 P a - dot3 P b + dot3 a b) ^ 2) ∧
    0 ≤ 4 * (1 - dot3 P a) * (1 - dot3 P b) - (1 - dot3 P a - dot3 P b + dot3 a b) ^ 2 := by
  simp only [dot3, Fin.sum_univ_three] at hP ha hb hn hna hnb ⊢
  exact face_height_scalar _ _ _ _ _ _ _ _ _ _ _ _ hP ha hb hn hna hnb

end Thomson.StarInst

namespace Thomson.StarInst7
open Thomson.StarInst

/-- Face-height row for a supporting face of height `h ≥ σ` with `c2 ≤ σ²`, `0 ≤ σ`. -/
theorem faceV_of_support (s : Star7) (c2 : ℚ) (q : V3 × V3) (n : V3) (σ : ℝ)
    (hP : dot3 s.P s.P = 1) (ha : dot3 q.1 q.1 = 1) (hb : dot3 q.2 q.2 = 1) (hn : dot3 n n = 1)
    (hna : dot3 n q.1 = dot3 n s.P) (hnb : dot3 n q.2 = dot3 n s.P)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ dot3 n s.P) (hc : (c2 : ℝ) ≤ σ ^ 2) : 0 ≤ faceV s c2 q := by
  obtain ⟨e, harea⟩ := face_height s.P q.1 q.2 n hP ha hb hn hna hnb
  unfold faceV
  rw [e]
  have hh : (c2 : ℝ) ≤ dot3 n s.P ^ 2 := le_trans hc (by nlinarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) harea]

end Thomson.StarInst7

/-! # Thomson energy as a pair sum over any ordering of the sites (Claude, 2026-12-11)

`energy p = Σ_{a<b} 1/|p_a - p_b|` is invariant under relabelling, and for unit vectors equals
`pairE` of the list of sites in any order. -/

namespace Thomson.StarBridge
open Finset Thomson.StarInst Thomson.StarInst7

/-- Ordered-pair sum of a symmetric function. -/
noncomputable def psum {n : ℕ} (g : V3 → V3 → ℝ) (q : Fin n → V3) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, if a < b then g (q a) (q b) else 0

theorem psum_half {n : ℕ} (g : V3 → V3 → ℝ) (hg : ∀ x y, g x y = g y x) (q : Fin n → V3) :
    2 * psum g q = ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then g (q a) (q b) else 0 := by
  unfold psum
  have h1 : ∑ a : Fin n, ∑ b : Fin n, (if a < b then g (q a) (q b) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if b < a then g (q a) (q b) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp [hg]
  rw [two_mul]
  conv_lhs => arg 2; rw [h1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

theorem psum_perm {n : ℕ} (g : V3 → V3 → ℝ) (hg : ∀ x y, g x y = g y x) (q : Fin n → V3) (σ : Fin n ≃ Fin n) :
    psum g (fun a => q (σ a)) = psum g q := by
  have h := psum_half g hg (fun a => q (σ a))
  have h' := psum_half g hg q
  have e : ∑ a : Fin n, ∑ b : Fin n, (if a ≠ b then g (q (σ a)) (q (σ b)) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if a ≠ b then g (q a) (q b) else 0) := by
    rw [← Equiv.sum_comp σ (fun a => ∑ b : Fin n, if a ≠ b then g (q a) (q b) else 0)]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp σ (fun b => if σ a ≠ b then g (q (σ a)) (q b) else 0)]
    apply Finset.sum_congr rfl; intro b _
    simp [σ.injective.ne_iff]
  linarith

theorem pairE_ofFn : ∀ {n : ℕ} (q : Fin n → V3), pairE (List.ofFn q) = psum (fun x y => 1 / chd x y) q := by
  intro n
  induction n with
  | zero => intro q; simp [pairE, psum]
  | succ n ih =>
    intro q
    rw [List.ofFn_succ, pairE, ih]
    unfold psum
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.succ_pos, if_true, lt_irrefl, if_false, zero_add,
      Fin.succ_lt_succ_iff, Fin.not_lt_zero]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
    try ring

theorem chd_comm' (a b : V3) : chd a b = chd b a := by
  unfold chd dot3; congr 2; congr 1; apply Finset.sum_congr rfl; intro i _; ring

theorem sqrt_sqDist (a b : V3) (ha : dot3 a a = 1) (hb : dot3 b b = 1) :
    Real.sqrt (Thomson.sqDistance a b) = chd a b := by
  unfold chd
  congr 1
  simp only [Thomson.sqDistance, dot3, Fin.sum_univ_three] at ha hb ⊢
  linear_combination ha + hb

theorem energy_pairE (p : Thomson.Configuration 11) (hs : Thomson.OnUnitSphere p) (σ : Fin 11 ≃ Fin 11) :
    Thomson.energy p = pairE (List.ofFn (fun a => p (σ a))) := by
  have hu : ∀ i, dot3 (p i) (p i) = 1 := fun i => by simpa [dot3, pow_two] using hs i
  rw [pairE_ofFn, psum_perm (fun x y => 1 / chd x y) (fun x y => by show 1 / chd x y = 1 / chd y x; rw [chd_comm']) p σ]
  unfold Thomson.energy psum
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs
  · rw [sqrt_sqDist _ _ (hu a) (hu b)]
  · rfl

end Thomson.StarBridge


/-! # The link cycle of a vertex of a triangulating mesh (Claude, 2026-12-11)

From `Triangulates p fs` (simplicial sphere): the link of `v` is a cycle `c : Fin d ↪ Fin 11`; every
cycle edge `{c k, c (k+1)}` spans a face `{v, c k, c (k+1)}` of `fs`; every face of `fs` through `v` is
of this form; and the neighbours of `v` are exactly the cycle vertices (so `d = deg v`). -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset

theorem hasVertex_iff' (g : Face) (x : Fin 11) : hasVertex g x = true ↔ x ∈ faceToFinset g := by
  obtain ⟨p, q, r⟩ := g
  simp only [hasVertex, faceToFinset, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((h | h) | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]

theorem mem_neighbors' (fs : List Face) (i j : Fin 11) :
    j ∈ neighbors fs i ↔ i ≠ j ∧ ∃ f ∈ fs, hasVertex f i = true ∧ hasVertex f j = true := by
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.any_eq_true]

theorem mem_F (fs : List Face) (s : Finset (Fin 11)) :
    s ∈ listToTriangulation fs ↔ ∃ g ∈ fs, faceToFinset g = s := by
  simp [listToTriangulation, List.mem_toFinset, List.mem_map]

/-- Successor on `Fin d`. -/
def nxt {d : ℕ} (hd : 0 < d) (k : Fin d) : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ hd⟩

theorem link_data {p : Configuration 11} {fs : List Face} (ht : Triangulates p fs) (v : Fin 11) :
    ∃ (d : ℕ) (hd : 3 ≤ d) (c : Fin d ↪ Fin 11), (∀ k, c k ≠ v) ∧
      (∀ k : Fin d, ∃ g ∈ fs, faceToFinset g = {v, c k, c (nxt (by omega) k)}) ∧
      (∀ g ∈ fs, v ∈ faceToFinset g → ∃ k : Fin d, faceToFinset g = {v, c k, c (nxt (by omega) k)}) ∧
      neighbors fs v = univ.image c := by
  obtain ⟨d, hd, c, hcv, hlink⟩ := ht.2.link_single_cycle v
  have hnx : ∀ k : Fin d, (⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = nxt (by omega) k := fun k => rfl
  -- every cycle edge spans a face through v
  have hface : ∀ k : Fin d, ∃ g ∈ fs, faceToFinset g = {v, c k, c (nxt (by omega) k)} := by
    intro k
    have he : ({c k, c (nxt (by omega) k)} : Finset (Fin 11)) ∈ linkEdges (listToTriangulation fs) v := by
      rw [hlink]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [hnx]⟩
    simp only [linkEdges, Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨s, ⟨hsF, hvs⟩, hse⟩ := he
    obtain ⟨g, hg, hgs⟩ := (mem_F fs s).mp hsF
    refine ⟨g, hg, ?_⟩
    rw [hgs, ← Finset.insert_erase hvs, hse]
  -- every face through v is a cycle face
  have hall : ∀ g ∈ fs, v ∈ faceToFinset g → ∃ k : Fin d, faceToFinset g = {v, c k, c (nxt (by omega) k)} := by
    intro g hg hvg
    have he : (faceToFinset g).erase v ∈ linkEdges (listToTriangulation fs) v := by
      simp only [linkEdges, Finset.mem_image, Finset.mem_filter]
      exact ⟨faceToFinset g, ⟨(mem_F fs _).mpr ⟨g, hg, rfl⟩, hvg⟩, rfl⟩
    rw [hlink] at he
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
    refine ⟨k, ?_⟩
    rw [← Finset.insert_erase hvg, ← hk, hnx]
  refine ⟨d, hd, c, hcv, hface, hall, ?_⟩
  ext j
  rw [mem_neighbors', Finset.mem_image]
  constructor
  · rintro ⟨hvj, g, hg, hgv, hgj⟩
    rw [hasVertex_iff'] at hgv hgj
    obtain ⟨k, hk⟩ := hall g hg hgv
    rw [hk] at hgj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgj
    rcases hgj with h | h | h
    · exact absurd h.symm hvj
    · exact ⟨k, Finset.mem_univ _, h.symm⟩
    · exact ⟨nxt (by omega) k, Finset.mem_univ _, h.symm⟩
  · rintro ⟨k, _, rfl⟩
    refine ⟨fun h => hcv k h.symm, ?_⟩
    obtain ⟨g, hg, hgk⟩ := hface k
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hasVertex_iff', hgk]; simp
    · rw [hasVertex_iff', hgk]; simp

/-- At a vertex of degree `d`, the cycle has length `d`. -/
theorem link_len {p : Configuration 11} {fs : List Face} (ht : Triangulates p fs) (v : Fin 11) :
    ∃ (c : Fin (neighbors fs v).card ↪ Fin 11) (hd : 3 ≤ (neighbors fs v).card), (∀ k, c k ≠ v) ∧
      (∀ k, ∃ g ∈ fs, faceToFinset g = {v, c k, c (nxt (by omega) k)}) ∧
      (∀ g ∈ fs, v ∈ faceToFinset g → ∃ k, faceToFinset g = {v, c k, c (nxt (by omega) k)}) ∧
      neighbors fs v = univ.image c := by
  obtain ⟨d, hd, c, hcv, hface, hall, hnb⟩ := link_data ht v
  have hcard : (neighbors fs v).card = d := by
    rw [hnb, Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_fin]
  subst hcard
  exact ⟨c, hd, hcv, hface, hall, hnb⟩

end Thomson.StarBridge



/-! # Nonneighbor dots (Claude, 2026-12-11)

If two sites `p i`, `p j` are not adjacent in a physical boundary mesh, then `p i · p j ≤ 2M - 1`
(`M` the pair cap). Proof (degree7_only/REPORT.md): otherwise the functional `x ↦ (p i + p j)·x` is
maximised over the sites only at `p i` and `p j`; the face whose cone contains the direction `p i + p j`
must then have both as corners. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable

theorem dot_add_left (a b v : Fin 3 → ℝ) : dot (fun k => a k + b k) v = dot a v + dot b v := by
  simp only [dot, Fin.sum_univ_three]; ring

set_option maxHeartbeats 4000000 in
theorem nonneighbor_dot {p : Configuration 11} {fs : List Face} (hphys : physical p fs)
    (M : ℝ) (hM0 : 0 ≤ M) (hM1 : M < 1) (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ M)
    (i j : Fin 11) (hij : i ≠ j) (hnb : j ∉ neighbors fs i) : dot (p i) (p j) ≤ 2 * M - 1 := by
  obtain ⟨hs, _hnc, hsup, hcone, _hdisj, _hcap', _⟩ := hphys
  by_contra hcon
  push_neg at hcon
  have hu : ∀ k, dot (p k) (p k) = 1 := fun k => by simpa [dot, pow_two] using hs k
  have hdM : dot (p i) (p j) ≤ M := hcap i j hij
  have hji : dot (p j) (p i) = dot (p i) (p j) := by simp only [dot, Fin.sum_univ_three]; ring
  have hK : 2 * M < 1 + dot (p i) (p j) := by linarith
  have hd1 : -1 < dot (p i) (p j) := by linarith
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = 2 + 2 * dot (p i) (p j) :=
    ⟨Real.sqrt (2 + 2 * dot (p i) (p j)), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
  let y : Fin 3 → ℝ := fun k => (p i k + p j k) / L
  have hdy : ∀ v, dot y v * L = dot (p i) v + dot (p j) v := by
    intro v; simp only [dot, Fin.sum_univ_three, y]; field_simp; ring
  have hdy' : ∀ v, dot v y * L = dot v (p i) + dot v (p j) := by
    intro v; simp only [dot, Fin.sum_univ_three, y]; field_simp; ring
  have hyy : dot y y = 1 := by
    have e := hdy y
    have e1 := hdy' (p i)
    have e2 := hdy' (p j)
    have c1 : dot (p i) y = dot y (p i) := by simp only [dot, Fin.sum_univ_three]; ring
    have c2 : dot (p j) y = dot y (p j) := by simp only [dot, Fin.sum_univ_three]; ring
    rw [c1, c2] at e
    rw [hu] at e1
    rw [hu, hji] at e2
    have hyL : (dot y y * L) * L = L ^ 2 := by
      rw [e]; nlinarith [e1, e2]
    have : dot y y * L ^ 2 = L ^ 2 := by nlinarith [hyL]
    have hL2' : 0 < L ^ 2 := by positivity
    field_simp at this ⊢
    nlinarith
  obtain ⟨f, hf, a, b, c, habc, hyf⟩ := hcone y hyy
  simp only [Bool.false_eq_true, if_false] at habc
  obtain ⟨ha, hb, hc⟩ := habc
  obtain ⟨n, hn, hpos, h2, h3, hup⟩ := hsup f hf
  have hcomb : ∀ v, dot y v = a * dot (p f.1) v + b * dot (p f.2.1) v + c * dot (p f.2.2) v := by
    intro v; simp only [dot, Fin.sum_univ_three, hyf]; ring
  have hcomb' : ∀ v, dot v y = a * dot v (p f.1) + b * dot v (p f.2.1) + c * dot v (p f.2.2) := by
    intro v; simp only [dot, Fin.sum_univ_three, hyf]; ring
  -- the support normal: (a+b+c) h L ≤ 2 h
  have hsum : (a + b + c) * L ≤ 2 := by
    have e1 := hcomb' n
    rw [h2, h3] at e1
    have e2 := hdy' n
    rw [e1] at e2
    have hi := hup i
    have hj := hup j
    have : (a + b + c) * L * dot n (p f.1) ≤ 2 * dot n (p f.1) := by nlinarith
    nlinarith
  -- the functional W(m) = (p i + p j)·p m
  have hWle : ∀ m, dot (p i) (p m) + dot (p j) (p m) ≤ 1 + dot (p i) (p j) := by
    intro m
    by_cases hmi : m = i
    · rw [hmi]; linarith [hu i, hji]
    · by_cases hmj : m = j
      · rw [hmj]; linarith [hu j]
      · have := hcap i m (Ne.symm hmi); have := hcap j m (Ne.symm hmj); linarith
  have hWlt : ∀ m, m ≠ i → m ≠ j → dot (p i) (p m) + dot (p j) (p m) < 1 + dot (p i) (p j) := by
    intro m hmi hmj
    have := hcap i m (Ne.symm hmi); have := hcap j m (Ne.symm hmj); linarith
  have hyw : (a * (dot (p i) (p f.1) + dot (p j) (p f.1)) + b * (dot (p i) (p f.2.1) + dot (p j) (p f.2.1)) +
      c * (dot (p i) (p f.2.2) + dot (p j) (p f.2.2))) * L = 2 + 2 * dot (p i) (p j) := by
    have e1 := hdy (p i)
    have e2 := hdy (p j)
    rw [hcomb] at e1 e2
    rw [hu, hji] at e1
    rw [hu] at e2
    have c1 : ∀ m, dot (p m) (p i) = dot (p i) (p m) := fun m => by simp only [dot, Fin.sum_univ_three]; ring
    have c2 : ∀ m, dot (p m) (p j) = dot (p j) (p m) := fun m => by simp only [dot, Fin.sum_univ_three]; ring
    rw [c1, c1, c1] at e1
    rw [c2, c2, c2] at e2
    nlinarith [e1, e2]
  have hK2 : (a + b + c) * (1 + dot (p i) (p j)) * L ≤ 2 + 2 * dot (p i) (p j) := by
    nlinarith [hsum, hd1]
  have hgap : 0 ≤ a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) ∧
      0 ≤ b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) ∧
      0 ≤ c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2))) :=
    ⟨mul_nonneg ha (sub_nonneg.mpr (hWle _)), mul_nonneg hb (sub_nonneg.mpr (hWle _)),
      mul_nonneg hc (sub_nonneg.mpr (hWle _))⟩
  have hzero : (a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) +
      b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) +
      c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2)))) * L ≤ 0 := by
    nlinarith [hyw, hK2]
  have hz : ∀ (x : ℝ) (m : Fin 11), 0 ≤ x → x * (1 + dot (p i) (p j) - (dot (p i) (p m) + dot (p j) (p m))) = 0 →
      m ≠ i → m ≠ j → x = 0 := by
    intro x m hx0 hx hmi hmj
    have := hWlt m hmi hmj
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact h0
    · linarith
  have hS : (a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) +
      b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) +
      c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2)))) ≤ 0 := by
    by_contra hc'; push_neg at hc'; have := mul_pos hc' hL; linarith
  have z1 : a * (1 + dot (p i) (p j) - (dot (p i) (p f.1) + dot (p j) (p f.1))) = 0 := by
    linarith [hgap.1, hgap.2.1, hgap.2.2]
  have z2 : b * (1 + dot (p i) (p j) - (dot (p i) (p f.2.1) + dot (p j) (p f.2.1))) = 0 := by
    linarith [hgap.1, hgap.2.1, hgap.2.2]
  have z3 : c * (1 + dot (p i) (p j) - (dot (p i) (p f.2.2) + dot (p j) (p f.2.2))) = 0 := by
    linarith [hgap.1, hgap.2.1, hgap.2.2]
  -- if `v` is not a corner, every positive weight sits on `u`, and then `p i + p j ∥ p u`
  have key : ∀ (u v : Fin 11), (u = i ∧ v = j ∨ u = j ∧ v = i) → (f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v) := by
    intro u v huv
    by_contra hnot
    push_neg at hnot
    obtain ⟨n1, n2, n3⟩ := hnot
    have hui : u = i ∨ u = j := by rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have corner : ∀ (x : ℝ) (m : Fin 11), 0 ≤ x →
        x * (1 + dot (p i) (p j) - (dot (p i) (p m) + dot (p j) (p m))) = 0 → m ≠ v →
        ∀ v', x * dot (p m) v' = (if m = u then x else 0) * dot (p u) v' := by
      intro x m hx0 hx hmv v'
      by_cases hmu : m = u
      · subst hmu; simp
      · have hx00 : x = 0 := by
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hz x m hx0 hx (h1 ▸ hmu) (h2 ▸ hmv)
          · exact hz x m hx0 hx (h2 ▸ hmv) (h1 ▸ hmu)
        simp [hx00]
    obtain ⟨α, hα⟩ : ∃ α : ℝ, ∀ v', dot y v' = α * dot (p u) v' :=
      ⟨(if f.1 = u then a else 0) + (if f.2.1 = u then b else 0) + (if f.2.2 = u then c else 0), fun v' => by
        rw [hcomb v', corner a _ ha z1 n1 v', corner b _ hb z2 n2 v', corner c _ hc z3 n3 v']; ring⟩
    have g : ∀ v', α * dot (p u) v' * L = dot (p i) v' + dot (p j) v' := by
      intro v'; rw [← hα v']; exact hdy v'
    have g1 := g (p i)
    have g2 := g (p j)
    have hdi : dot (p i) (p i) = 1 := hu i
    have hdj : dot (p j) (p j) = 1 := hu j
    have hpos1 : 0 < (1 + dot (p i) (p j)) * (1 - dot (p i) (p j)) := mul_pos (by linarith) (by linarith)
    rcases hui with hui | hui
    · rw [hui] at g1 g2
      rw [hdi, hji] at g1
      rw [hdj] at g2
      have e : (1 + dot (p i) (p j)) * (dot (p i) (p j) - 1) = 0 := by
        linear_combination (-dot (p i) (p j)) * g1 + g2
      nlinarith [e, hpos1]
    · rw [hui] at g1 g2
      rw [hdi, hji] at g1
      rw [hdj] at g2
      have e : (1 + dot (p i) (p j)) * (dot (p i) (p j) - 1) = 0 := by
        linear_combination g1 + (-dot (p i) (p j)) * g2
      nlinarith [e, hpos1]
  have hfi := key j i (Or.inr ⟨rfl, rfl⟩)
  have hfj := key i j (Or.inl ⟨rfl, rfl⟩)
  apply hnb
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.any_eq_true]
  refine ⟨hij, f, hf, ?_⟩
  simp only [hasVertex, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨by rcases hfi with h | h | h <;> simp [h], by rcases hfj with h | h | h <;> simp [h]⟩

end Thomson.StarBridge


/-! # The star of a degree-7 vertex satisfies the range and face hypotheses (Claude, 2026-12-11)

Degree-7 version of `BridgeStar8`: for a physical triangulating mesh and a vertex `v` of degree 7, the link
cycle `c` and the three other sites `o` form a `Star7` whose pair energy is the Thomson energy, all of whose
sample dots lie in the type intervals of the certificate (`Rng7`), and whose link faces satisfy the
face-height row. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset Thomson.StarInst Thomson.StarInst7 Thomson.Sem

def starOf7 (p : Configuration 11) (v : Fin 11) (c : Fin 7 → Fin 11) (o : Fin 3 → Fin 11) : Star7 :=
  ⟨p v, fun m => p (c m), fun j => p (o j)⟩

/-- `c` is the link cycle of `v` (consecutive pairs span faces) and `o` the three other sites. -/
structure IsStar7 (fs : List Face) (v : Fin 11) (c : Fin 7 → Fin 11) (o : Fin 3 → Fin 11) : Prop where
  cinj : Function.Injective c
  oinj : Function.Injective o
  cv : ∀ k, c k ≠ v
  ov : ∀ j, o j ≠ v
  oc : ∀ j k, o j ≠ c k
  face : ∀ k : Fin 7, ∃ g ∈ fs, faceToFinset g = {v, c k, c (k + 1)}
  allf : ∀ g ∈ fs, v ∈ faceToFinset g → ∃ k : Fin 7, faceToFinset g = {v, c k, c (k + 1)}
  nonnb : ∀ j, o j ∉ neighbors fs v

theorem exists_star7 {p : Configuration 11} {fs : List Face} (ht : Triangulates p fs) (v : Fin 11)
    (h7 : (neighbors fs v).card = 7) : ∃ c o, IsStar7 fs v c o := by
  obtain ⟨c0, hd, hcv, hface, hall, hnb⟩ := link_len ht v
  let c : Fin 7 → Fin 11 := fun k => c0 (Fin.cast h7.symm k)
  have hnx : ∀ k : Fin 7, nxt (by omega) (Fin.cast h7.symm k) = Fin.cast h7.symm (k + 1) := by
    intro k; ext; simp [nxt, Fin.val_add, h7]
  have hsub : neighbors fs v ⊆ univ.erase v := by
    intro j hj
    rw [mem_neighbors'] at hj
    exact Finset.mem_erase.mpr ⟨fun h => hj.1 h.symm, Finset.mem_univ _⟩
  set O := (univ.erase v) \ neighbors fs v with hO
  have hcardO : O.card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [h7, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
    rw [hO]; omega
  let o : Fin 3 → Fin 11 := fun j => O.orderEmbOfFin hcardO j
  have hoO : ∀ j, o j ∈ O := fun j => Finset.orderEmbOfFin_mem O hcardO j
  refine ⟨c, o, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b h; exact Fin.cast_injective _ (c0.injective h)
  · intro a b h; exact (O.orderEmbOfFin hcardO).injective h
  · intro k; exact hcv _
  · intro j h; have := hoO j; rw [hO, Finset.mem_sdiff, Finset.mem_erase] at this; exact this.1.1 h
  · intro j k h
    have := hoO j
    rw [hO, Finset.mem_sdiff] at this
    apply this.2
    rw [hnb, h]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · intro k
    obtain ⟨g, hg, hgk⟩ := hface (Fin.cast h7.symm k)
    exact ⟨g, hg, by rw [hgk, hnx]⟩
  · intro g hg hvg
    obtain ⟨k, hk⟩ := hall g hg hvg
    refine ⟨Fin.cast h7 k, ?_⟩
    have e1 : c (Fin.cast h7 k) = c0 k := by simp [c]
    have e2 : nxt (by omega) k = Fin.cast h7.symm (Fin.cast h7 k + 1) := by
      rw [← hnx]; simp
    rw [hk, e1, e2]
  · intro j; have := hoO j; rw [hO, Finset.mem_sdiff] at this; exact this.2

/-! ## Dots of the sites -/

section dots
variable {p : Configuration 11} {fs : List Face}

theorem unit_of (hs : OnUnitSphere p) (i : Fin 11) : dot3 (p i) (p i) = 1 := by
  simpa [dot3, pow_two] using hs i

theorem dot_ge_neg_one (hs : OnUnitSphere p) (i j : Fin 11) : -1 ≤ dot3 (p i) (p j) := by
  have hi := unit_of hs i
  have hj := unit_of hs j
  simp only [dot3, Fin.sum_univ_three] at hi hj ⊢
  nlinarith [sq_nonneg (p i 0 + p j 0), sq_nonneg (p i 1 + p j 1), sq_nonneg (p i 2 + p j 2)]

theorem dot3_eq (a b : Fin 3 → ℝ) : dot3 a b = Thomson.dot a b := rfl

/-- Two corners of a supporting face: the plane height bounds their dot from below. -/
theorem face_corner_dot (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    {g : Face} (hg : g ∈ fs) {x y : Fin 11} (hx : x ∈ faceToFinset g) (hy : y ∈ faceToFinset g) :
    -2258 / 10000 ≤ dot3 (p x) (p y) ∧ ∃ n : Fin 3 → ℝ, Thomson.dot n n = 1 ∧ 6222 / 10000 ≤ Thomson.dot n (p x) ∧
      Thomson.dot n (p y) = Thomson.dot n (p x) := by
  obtain ⟨n, hn, hpos, h2, h3, hup⟩ := hsup g hg
  have hcorner : ∀ z ∈ faceToFinset g, Thomson.dot n (p z) = Thomson.dot n (p g.1) := by
    intro z hz
    simp only [faceToFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rfl
    · exact h2
    · exact h3
  have hxh := hcorner x hx
  have hyh := hcorner y hy
  have hh : 6222 / 10000 ≤ Thomson.dot n (p g.1) := hσ n _ hn hup
  have hux := unit_of hs x
  have huy := unit_of hs y
  refine ⟨?_, n, hn, by rw [hxh]; exact hh, by rw [hxh, hyh]⟩
  -- 2 h² - 1 ≤ x·y for two points on the plane n·z = h
  have key : dot3 (p x) (p y) - (2 * Thomson.dot n (p g.1) ^ 2 - 1) =
      ((p x 0 + p y 0 - 2 * Thomson.dot n (p g.1) * n 0) ^ 2 + (p x 1 + p y 1 - 2 * Thomson.dot n (p g.1) * n 1) ^ 2 +
        (p x 2 + p y 2 - 2 * Thomson.dot n (p g.1) * n 2) ^ 2) / 2 := by
    rw [← hxh] at hyh
    simp only [dot3, Thomson.dot, Fin.sum_univ_three] at hn hxh hyh hux huy ⊢
    rw [← hxh]
    linear_combination (-1 / 2) * hux + (-1 / 2) * huy +
      (-2 * (n 0 * p x 0 + n 1 * p x 1 + n 2 * p x 2) ^ 2) * hn +
      (2 * (n 0 * p x 0 + n 1 * p x 1 + n 2 * p x 2)) * hyh
  have : 0 ≤ dot3 (p x) (p y) - (2 * Thomson.dot n (p g.1) ^ 2 - 1) := by rw [key]; positivity
  nlinarith [mul_le_mul hh hh (by norm_num) (by linarith)]

end dots

/-! ## The star: samples, ranges, faces -/

section star
variable {p : Configuration 11} {fs : List Face} {v : Fin 11} {c : Fin 7 → Fin 11} {o : Fin 3 → Fin 11}

theorem m7_add (m d : ℕ) : m7 (m + d) = m7 m + m7 d := by
  ext; simp [m7, Fin.val_add, Nat.add_mod]

theorem m7_ne (m d : ℕ) (h1 : 1 ≤ d) (h6 : d ≤ 6) : m7 (m + d) ≠ m7 m := by
  intro h; have := congrArg Fin.val h; simp [m7] at this; omega

theorem face_normal (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    {g : Face} (hg : g ∈ fs) : ∃ n : Fin 3 → ℝ, ∃ h : ℝ, Thomson.dot n n = 1 ∧ 6222 / 10000 ≤ h ∧
      ∀ z ∈ faceToFinset g, Thomson.dot n (p z) = h := by
  obtain ⟨n, hn, _hpos, h2, h3, hup⟩ := hsup g hg
  refine ⟨n, _, hn, hσ n _ hn hup, ?_⟩
  intro z hz
  simp only [faceToFinset, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · rfl
  · exact h2
  · exact h3

set_option maxHeartbeats 4000000 in
/-- Everything about one sample pair, by type. -/
theorem samp_facts7 (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot3 (p j) (p k) ≤ 283449 / 500000)
    (hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1)
    (hst : IsStar7 fs v c o) (sc : Thomson.Star.Scheme)
    (hlo : ∀ g < 7, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1))
    (hhi : ∀ g < 7, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1) :
    ∀ g < 7, ∀ q ∈ (starOf7 p v c o).samp g, dot3 q.1 q.2 < 1 ∧ inR sc g (dot3 q.1 q.2) ∧
      (2 ≤ g → inR sc (paL.getD g 0) (dot3 (starOf7 p v c o).P q.1) ∧ inR sc (pbL.getD g 0) (dot3 (starOf7 p v c o).P q.2)) := by
  have lo : ∀ g < 7, ((sc.cst g).1 : ℝ) - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1) := by
    intro g hg
    have := hlo g hg
    split_ifs at this ⊢ <;> [exact_mod_cast this; exact_mod_cast this]
  have hi : ∀ g < 7, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000 : ℝ) ≤ ((sc.cst g).1 : ℝ) + (sc.cst g).2.1 := by
    intro g hg
    have := hhi g hg
    split_ifs at this ⊢
    · have h' : ((2 * (283449 / 500000) - 1 : ℚ) : ℝ) ≤ (((sc.cst g).1 + (sc.cst g).2.1 : ℚ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢; linarith
    · have h' : ((283449 / 500000 : ℚ) : ℝ) ≤ (((sc.cst g).1 + (sc.cst g).2.1 : ℚ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢; linarith
  have anyB : ∀ a b : Fin 11, a ≠ b → -1 ≤ dot3 (p a) (p b) ∧ dot3 (p a) (p b) ≤ 283449 / 500000 :=
    fun a b h => ⟨dot_ge_neg_one hs a b, hcap a b h⟩
  have faceB : ∀ k : Fin 7, ∀ a b : Fin 11, a ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) →
      b ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) → -2258 / 10000 ≤ dot3 (p a) (p b) := by
    intro k a b ha hb
    obtain ⟨g, hg, hgk⟩ := hst.face k
    exact (face_corner_dot hs hsup hσ hg (hgk ▸ ha) (hgk ▸ hb)).1
  have cB : ∀ k : Fin 7, -2258 / 10000 ≤ dot3 (p v) (p (c k)) ∧ dot3 (p v) (p (c k)) ≤ 283449 / 500000 :=
    fun k => ⟨faceB k v (c k) (by simp) (by simp), hcap v (c k) (fun h => hst.cv k h.symm)⟩
  have oB : ∀ j, -1 ≤ dot3 (p v) (p (o j)) ∧ dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1 :=
    fun j => ⟨dot_ge_neg_one hs v (o j), hnn j⟩
  have inC : ∀ t : ℝ, -2258 / 10000 ≤ t → t ≤ 283449 / 500000 → ∀ g, g < 7 → (g = 0 ∨ g = 2) →
      g ≠ 1 → inR sc g t := by
    intro t h1 h2 g hg hg02 hg1
    have l := lo g hg; have u := hi g hg
    rw [if_pos hg02] at l; rw [if_neg hg1] at u
    exact ⟨by linarith, by linarith⟩
  have inO : ∀ t : ℝ, -1 ≤ t → t ≤ 2 * (283449 / 500000) - 1 → inR sc 1 t := by
    intro t h1 h2
    have l := lo 1 (by norm_num); have u := hi 1 (by norm_num)
    rw [if_neg (by norm_num)] at l; rw [if_pos rfl] at u
    exact ⟨by linarith, by linarith⟩
  have inA : ∀ t : ℝ, -1 ≤ t → t ≤ 283449 / 500000 → ∀ g, g < 7 → 3 ≤ g → inR sc g t := by
    intro t h1 h2 g hg hg3
    have l := lo g hg; have u := hi g hg
    rw [if_neg (by omega)] at l; rw [if_neg (by omega)] at u
    exact ⟨by linarith, by linarith⟩
  have M1 : (283449 / 500000 : ℝ) < 1 := by norm_num
  have cyE : ∀ m, (starOf7 p v c o).cy m = p (c (m7 m)) := fun m => rfl
  have PE : (starOf7 p v c o).P = p v := rfl
  have oE : ∀ j, (starOf7 p v c o).o j = p (o j) := fun j => rfl
  have cne : ∀ m d, 1 ≤ d → d ≤ 6 → c (m7 m) ≠ c (m7 (m + d)) :=
    fun m d h1 h6 h => m7_ne m d h1 h6 (hst.cinj h).symm
  intro g hg q hq
  have hg' : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- C
    change q ∈ (starOf7 p v c o).sC at hq
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hq
    simp only [PE, cyE]
    obtain ⟨b1, b2⟩ := cB (m7 m)
    exact ⟨by linarith, inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), fun h => absurd h (by norm_num)⟩
  · -- O
    change q ∈ (starOf7 p v c o).sO at hq
    simp only [Star7.sO, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [PE, oE]
    · exact ⟨by linarith [(oB 0).2], inO _ (oB 0).1 (oB 0).2, fun h => absurd h (by norm_num)⟩
    · exact ⟨by linarith [(oB 1).2], inO _ (oB 1).1 (oB 1).2, fun h => absurd h (by norm_num)⟩
    · exact ⟨by linarith [(oB 2).2], inO _ (oB 2).1 (oB 2).2, fun h => absurd h (by norm_num)⟩
  · -- s1
    change q ∈ (starOf7 p v c o).sS 1 at hq
    simp only [Star7.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have e1 : m7 (m + 1) = m7 m + 1 := by rw [m7_add]; rfl
    have e6 : m7 (m + 6) = m7 m + 6 := by rw [m7_add]; rfl
    have e61 : m7 m + 6 + 1 = m7 m := by ext; simp [m7, Fin.val_add]; omega
    have hm6 : m + 7 - 1 = m + 6 := by omega
    obtain ⟨b1, b2⟩ := cB (m7 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m7 (m + 1))
      have hlow : -2258 / 10000 ≤ dot3 (p (c (m7 m))) (p (c (m7 (m + 1)))) := by
        rw [e1]; exact faceB (m7 m) _ _ (by simp) (by simp)
      have hup := hcap _ _ (cne m 1 (by norm_num) (by norm_num))
      exact ⟨by linarith, inC _ hlow hup 2 (by norm_num) (Or.inr rfl) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hm6]
      obtain ⟨b3, b4⟩ := cB (m7 (m + 6))
      have hlow : -2258 / 10000 ≤ dot3 (p (c (m7 m))) (p (c (m7 (m + 6)))) := by
        rw [e6]
        have := faceB (m7 m + 6) (c (m7 m)) (c (m7 m + 6)) (by rw [e61]; simp) (by simp)
        exact this
      have hup := hcap _ _ (cne m 6 (by norm_num) (by norm_num))
      exact ⟨by linarith, inC _ hlow hup 2 (by norm_num) (Or.inr rfl) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- s2
    change q ∈ (starOf7 p v c o).sS 2 at hq
    simp only [Star7.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have hmd : m + 7 - 2 = m + 5 := by omega
    obtain ⟨b1, b2⟩ := cB (m7 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m7 (m + 2))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 2 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 3 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hmd]
      obtain ⟨b3, b4⟩ := cB (m7 (m + 5))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 5 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 3 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- s3
    change q ∈ (starOf7 p v c o).sS 3 at hq
    simp only [Star7.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    have hmd : m + 7 - 3 = m + 4 := by omega
    obtain ⟨b1, b2⟩ := cB (m7 m)
    rcases hq with rfl | rfl
    · simp only [cyE, PE]
      obtain ⟨b3, b4⟩ := cB (m7 (m + 3))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 3 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 4 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
    · simp only [cyE, PE, hmd]
      obtain ⟨b3, b4⟩ := cB (m7 (m + 4))
      obtain ⟨l, u⟩ := anyB _ _ (cne m 4 (by norm_num) (by norm_num))
      exact ⟨by linarith, inA _ l u 4 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inC _ b3 b4 0 (by norm_num) (Or.inl rfl) (by norm_num)⟩⟩
  · -- co
    change q ∈ (starOf7 p v c o).sCO at hq
    simp only [Star7.sCO, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
    obtain ⟨m, _, hq⟩ := hq
    obtain ⟨b1, b2⟩ := cB (m7 m)
    rcases hq with rfl | rfl | rfl
    · simp only [cyE, PE, oE]
      obtain ⟨l, u⟩ := anyB (c (m7 m)) (o 0) (fun h => hst.oc 0 (m7 m) h.symm)
      exact ⟨by linarith, inA _ l u 5 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inO _ (oB 0).1 (oB 0).2⟩⟩
    · simp only [cyE, PE, oE]
      obtain ⟨l, u⟩ := anyB (c (m7 m)) (o 1) (fun h => hst.oc 1 (m7 m) h.symm)
      exact ⟨by linarith, inA _ l u 5 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inO _ (oB 1).1 (oB 1).2⟩⟩
    · simp only [cyE, PE, oE]
      obtain ⟨l, u⟩ := anyB (c (m7 m)) (o 2) (fun h => hst.oc 2 (m7 m) h.symm)
      exact ⟨by linarith, inA _ l u 5 (by norm_num) (by norm_num),
        fun _ => ⟨inC _ b1 b2 0 (by norm_num) (Or.inl rfl) (by norm_num), inO _ (oB 2).1 (oB 2).2⟩⟩
  · -- oo
    change q ∈ (starOf7 p v c o).sOO at hq
    simp only [Star7.sOO, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [oE, PE]
    · obtain ⟨l, u⟩ := anyB (o 0) (o 1) (fun h => absurd (hst.oinj h) (by decide))
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩
    · obtain ⟨l, u⟩ := anyB (o 1) (o 0) (fun h => absurd (hst.oinj h) (by decide))
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩
    · obtain ⟨l, u⟩ := anyB (o 0) (o 2) (fun h => absurd (hst.oinj h) (by decide))
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩
    · obtain ⟨l, u⟩ := anyB (o 2) (o 0) (fun h => absurd (hst.oinj h) (by decide))
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩
    · obtain ⟨l, u⟩ := anyB (o 1) (o 2) (fun h => absurd (hst.oinj h) (by decide))
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩
    · obtain ⟨l, u⟩ := anyB (o 2) (o 1) (fun h => absurd (hst.oinj h) (by decide))
      exact ⟨by linarith, inA _ l u 6 (by norm_num) (by norm_num),
        fun _ => ⟨inO _ (oB _).1 (oB _).2, inO _ (oB _).1 (oB _).2⟩⟩

/-- Face-height rows of the link faces. -/
theorem face_of_star7 (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hst : IsStar7 fs v c o) (c2 : ℚ) (hc2 : (c2 : ℝ) ≤ (6222 / 10000) ^ 2) :
    ∀ q ∈ (starOf7 p v c o).samp 2, 0 ≤ faceV (starOf7 p v c o) c2 q := by
  intro q hq
  change q ∈ (starOf7 p v c o).sS 1 at hq
  simp only [Star7.sS, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hq
  obtain ⟨m, _, hq⟩ := hq
  have e1 : m7 (m + 1) = m7 m + 1 := by rw [m7_add]; rfl
  have e6 : m7 (m + 6) = m7 m + 6 := by rw [m7_add]; rfl
  have e61 : m7 m + 6 + 1 = m7 m := by ext; simp [m7, Fin.val_add]; omega
  have hm6 : m + 7 - 1 = m + 6 := by omega
  have use : ∀ (k : Fin 7) (a b : Fin 11), a ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) →
      b ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) → 0 ≤ faceV (starOf7 p v c o) c2 (p a, p b) := by
    intro k a b ha hb
    obtain ⟨g, hg, hgk⟩ := hst.face k
    obtain ⟨n, h, hn, hh, hall⟩ := face_normal hsup hσ hg
    have hv : Thomson.dot n (p v) = h := hall v (by rw [hgk]; simp)
    have hav : Thomson.dot n (p a) = h := hall a (hgk ▸ ha)
    have hbv : Thomson.dot n (p b) = h := hall b (hgk ▸ hb)
    exact faceV_of_support (starOf7 p v c o) c2 (p a, p b) n (6222 / 10000) (unit_of hs v) (unit_of hs a)
      (unit_of hs b) hn (by show Thomson.dot n (p a) = Thomson.dot n (p v); rw [hav, hv])
      (by show Thomson.dot n (p b) = Thomson.dot n (p v); rw [hbv, hv])
      (by norm_num) (by show (6222 / 10000 : ℝ) ≤ Thomson.dot n (p v); rw [hv]; exact hh) hc2
  rcases hq with rfl | rfl
  · show 0 ≤ faceV (starOf7 p v c o) c2 (p (c (m7 m)), p (c (m7 (m + 1))))
    rw [e1]; exact use (m7 m) _ _ (by simp) (by simp)
  · show 0 ≤ faceV (starOf7 p v c o) c2 (p (c (m7 m)), p (c (m7 (m + 7 - 1))))
    rw [hm6, e6]; exact use (m7 m + 6) _ _ (by rw [e61]; simp) (by simp)

/-- The geometric hypotheses `Geo7` for the star of a degree-7 vertex, except the convex-turn and
face-azimuth rows, which are passed through. -/
theorem geo7_of_star (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot3 (p j) (p k) ≤ 283449 / 500000)
    (hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1)
    (hst : IsStar7 fs v c o) (sc : Thomson.Star.Scheme)
    (hlo : ∀ g < 7, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1))
    (hhi : ∀ g < 7, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1)
    (c2 : ℚ) (hc2 : (c2 : ℝ) ≤ (6222 / 10000) ^ 2) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (FP : Thomson.Sem.CS3) (K : ℚ)
    (hturn : ∀ i < cvxD.length, ∀ m ∈ List.range 7,
      0 ≤ turnV sc (starOf7 p v c o) (cvxD.getD i ([], 0)) ((starOf7 p v c o).cy m) ((starOf7 p v c o).cy (m + 1)) +
        turnV sc (starOf7 p v c o) (cvxD.getD i ([], 0)) ((starOf7 p v c o).cy m) ((starOf7 p v c o).cy (m + 7 - 1)))
    (hang : avg ((starOf7 p v c o).samp 2) (polyAt sc (starOf7 p v c o) FP) ≤ K) :
    Geo7 sc (starOf7 p v c o) c2 cvxD FP K := by
  have F := samp_facts7 hs hsup hσ hcap hnn hst sc hlo hhi
  exact ⟨fun g hg q hq => (F g hg q hq).1, unit_of hs v, fun m => unit_of hs _, fun j => unit_of hs _,
    fun g hg q hq => (F g hg q hq).2, face_of_star7 hs hsup hσ hst c2 hc2, hturn, hang⟩

/-- The labelling `P, c 0 … c 6, o 0, o 1, o 2` of the eleven sites. -/
def lab7 (v : Fin 11) (c : Fin 7 → Fin 11) (o : Fin 3 → Fin 11) : Fin 11 → Fin 11 :=
  ![v, c (m7 0), c (m7 1), c (m7 2), c (m7 3), c (m7 4), c (m7 5), c (m7 6), o 0, o 1, o 2]

set_option maxHeartbeats 4000000 in
theorem lab7_inj (hst : IsStar7 fs v c o) : Function.Injective (lab7 v c o) := by
  have h1 : ∀ k, v ≠ c k := fun k h => hst.cv k h.symm
  have h2 : ∀ j, v ≠ o j := fun j h => hst.ov j h.symm
  have h3 : ∀ j k, c k ≠ o j := fun j k h => hst.oc j k h.symm
  have h4 : ∀ j k, o j ≠ c k := hst.oc
  have h5 : ∀ k, c k ≠ v := hst.cv
  have h6 : ∀ j, o j ≠ v := hst.ov
  have hc : ∀ a b, c a = c b ↔ a = b := fun a b => hst.cinj.eq_iff
  have ho : ∀ a b, o a = o b ↔ a = b := fun a b => hst.oinj.eq_iff
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [lab7, m7, h1, h2, h3, h4, h5, h6, hc, ho] at h ⊢

theorem energy_star7 (hs : OnUnitSphere p) (hst : IsStar7 fs v c o) :
    Thomson.energy p = pairE (pts7 (starOf7 p v c o)) := by
  have hinj := lab7_inj hst
  rw [energy_pairE p hs (Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)]
  congr 1
  all_goals simp [List.ofFn_succ, pts7, starOf7, Star7.cy, lab7]

end star

end Thomson.StarBridge

/-! # Link sums for a degree-7 star (Claude, 2026-12-11; port of `BridgeAng8`)

The average over the fourteen `s1` samples of the star of a degree-7 vertex of any pair function `Φ` is
`(1/7) Σ_k (Φ(c k, c (k+1)) + Φ(c (k+1), c k))/2`; the sum over the faces of the mesh at `v` of a symmetric
function of the two other corners is the same sum over the seven link edges. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset Thomson.StarInst
open Thomson.StarInst7 Thomson.Sem

section ang7
variable {p : Configuration 11} {fs : List Face} {v : Fin 11} {c : Fin 7 → Fin 11} {o : Fin 3 → Fin 11}

theorem fin7_a : ∀ k : Fin 7, k + 1 + 1 ≠ k := by decide
theorem fin7_b : ∀ k : Fin 7, k + 1 ≠ k := by decide

theorem m7_val (k : Fin 7) : m7 k.val = k := by ext; simp [m7, Nat.mod_eq_of_lt k.isLt]

theorem m7_val_succ (k : Fin 7) : m7 (k.val + 1) = k + 1 := by
  rw [m7_add, m7_val]; rfl

/-- The `s1` average of any pair function. -/
theorem avg_link7 (Φ : V3 × V3 → ℝ) :
    avg ((starOf7 p v c o).samp 2) Φ =
      (1 / 7) * ∑ k : Fin 7, (Φ (p (c k), p (c (k + 1))) + Φ (p (c (k + 1)), p (c k))) / 2 := by
  set s := starOf7 p v c o with hsdef
  have hlist : s.samp 2 = (List.range 7).flatMap (fun m => [(s.cy m, s.cy (m + 1)), (s.cy m, s.cy (m + 7 - 1))]) := rfl
  have hR : ∑ k : Fin 7, (Φ (p (c k), p (c (k + 1))) + Φ (p (c (k + 1)), p (c k))) / 2 =
      ∑ m ∈ range 7, (Φ (s.cy m, s.cy (m + 1)) + Φ (s.cy (m + 1), s.cy m)) / 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => (Φ (s.cy m, s.cy (m + 1)) + Φ (s.cy (m + 1), s.cy m)) / 2) 7]
    apply Finset.sum_congr rfl; intro k _
    show (Φ (p (c k), p (c (k + 1))) + Φ (p (c (k + 1)), p (c k))) / 2 =
      (Φ (p (c (m7 k.val)), p (c (m7 (k.val + 1)))) + Φ (p (c (m7 (k.val + 1))), p (c (m7 k.val)))) / 2
    rw [m7_val, m7_val_succ]
  rw [hR, hlist]
  simp only [avg, range7, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [hsdef, starOf7, Star7.cy, m7]
  norm_num
  ring

/-- Faces through `v` ↔ link edges. `oth g` lists the two corners of `g` other than `v`. -/
theorem facesum_link7 {p : Configuration 11} (ht : Triangulates p fs) (hst : IsStar7 fs v c o)
    (oth : Face → Fin 11 × Fin 11)
    (hoth : ∀ g ∈ fs, v ∈ faceToFinset g → faceToFinset g = {v, (oth g).1, (oth g).2} ∧ (oth g).1 ≠ v ∧ (oth g).2 ≠ v)
    (H : Fin 11 → Fin 11 → ℝ) (hH : ∀ a b, H a b = H b a) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g v)).toFinset, H (oth g).1 (oth g).2 =
      ∑ k : Fin 7, H (c k) (c (k + 1)) ∧ ((fs.filter (fun g => hasVertex g v)).toFinset).card = 7 := by
  classical
  choose e he hek using hst.face
  have hinjF : ∀ g ∈ fs, ∀ g' ∈ fs, faceToFinset g = faceToFinset g' → g = g' :=
    fun g hg g' hg' h => List.inj_on_of_nodup_map ht.1 hg hg' h
  have hcv : ∀ k, c k ≠ v := hst.cv
  have e_inj : Function.Injective e := by
    intro k k' h
    have hs : ({v, c k, c (k + 1)} : Finset (Fin 11)) = {v, c k', c (k' + 1)} := by rw [← hek k, ← hek k', h]
    have m1 : c k ∈ ({v, c k', c (k' + 1)} : Finset (Fin 11)) := by rw [← hs]; simp
    have m2 : c (k + 1) ∈ ({v, c k', c (k' + 1)} : Finset (Fin 11)) := by rw [← hs]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with h1 | h1 | h1
    · exact absurd h1 (hcv k)
    · exact hst.cinj h1
    · have hk : k = k' + 1 := hst.cinj h1
      rcases m2 with h2 | h2 | h2
      · exact absurd h2 (hcv _)
      · have h3 : k + 1 = k' := hst.cinj h2
        rw [hk] at h3
        exact absurd h3 (fin7_a k')
      · have h3 : k + 1 = k' + 1 := hst.cinj h2
        rw [hk] at h3
        exact absurd (add_right_cancel h3) (fin7_b k')
  have hT : (fs.filter (fun g => hasVertex g v)).toFinset = univ.image e := by
    ext g
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, hgv⟩
      rw [hasVertex_iff'] at hgv
      obtain ⟨k, hk⟩ := hst.allf g hg hgv
      exact ⟨k, hinjF _ (he k) _ hg (by rw [hek k, hk])⟩
    · rintro ⟨k, rfl⟩
      refine ⟨he k, ?_⟩
      rw [hasVertex_iff', hek k]; simp
  rw [hT, Finset.sum_image (fun k _ k' _ h => e_inj h), Finset.card_image_of_injective _ e_inj]
  refine ⟨?_, by simp⟩
  apply Finset.sum_congr rfl; intro k _
  obtain ⟨hset, h1, h2⟩ := hoth (e k) (he k) (by rw [hek k]; simp)
  rw [hek k] at hset
  have a1 : (oth (e k)).1 ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) := by rw [hset]; simp
  have a2 : (oth (e k)).2 ∈ ({v, c k, c (k + 1)} : Finset (Fin 11)) := by rw [hset]; simp
  have b1 : c k ∈ ({v, (oth (e k)).1, (oth (e k)).2} : Finset (Fin 11)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 b1
  have hne : c k ≠ c (k + 1) := fun h => fin7_b k (hst.cinj h).symm
  have b2 : c (k + 1) ∈ ({v, (oth (e k)).1, (oth (e k)).2} : Finset (Fin 11)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at b2
  rcases a1 with a1 | a1 | a1
  · exact absurd a1 h1
  · rcases a2 with a2 | a2 | a2
    · exact absurd a2 h2
    · exfalso
      rcases b2 with b2 | b2 | b2
      · exact hcv _ b2
      · exact hne (b2.trans a1).symm
      · exact hne (b2.trans a2).symm
    · rw [a1, a2]
  · rcases a2 with a2 | a2 | a2
    · exact absurd a2 h2
    · rw [a1, a2, hH]
    · exfalso
      rcases b1 with b1 | b1 | b1
      · exact hcv k b1
      · exact hne (b1.trans a1)
      · exact hne (b1.trans a2)

end ang7

end Thomson.StarBridge


/-! # The planar convex-turn inequality (Claude, 2026-12-11)

At a corner `Y` of a convex polygon whose two edge lines `ν₁·x = const`, `ν₂·x = const` have the origin
strictly inside, with the two neighbours on weakly opposite sides of the line through `0` and `Y`: the
unit vectors from the neighbours towards `Y` have a nonnegative sum against `Y`. Written with
`d₁ = (a1, a2)`, `d₂ = (b1, b2)` (neighbour − corner) and `w = (w1, w2) = −Y`:
`d₁·w/|d₁| + d₂·w/|d₂| ≥ 0`. -/

namespace Thomson.StarTurn

set_option maxHeartbeats 4000000 in
theorem turn2d (a1 a2 b1 b2 w1 w2 m1 m2 n1 n2 s1 s2 : ℝ)
    (hd1 : 0 < a1 ^ 2 + a2 ^ 2) (hd2 : 0 < b1 ^ 2 + b2 ^ 2)
    (hs1p : 0 < s1) (hs2p : 0 < s2) (hs1s : s1 ^ 2 = a1 ^ 2 + a2 ^ 2) (hs2s : s2 ^ 2 = b1 ^ 2 + b2 ^ 2)
    (h1 : m1 * a1 + m2 * a2 = 0) (h2 : m1 * b1 + m2 * b2 ≤ 0) (h3 : m1 * w1 + m2 * w2 < 0)
    (h4 : n1 * b1 + n2 * b2 = 0) (h5 : n1 * a1 + n2 * a2 ≤ 0) (h6 : n1 * w1 + n2 * w2 < 0)
    (hopp : (w1 * a2 - w2 * a1) * (w1 * b2 - w2 * b1) ≤ 0) :
    0 ≤ (a1 * w1 + a2 * w2) / s1 + (b1 * w1 + b2 * w2) / s2 := by
  -- edge-line identities (κ = a1 b2 - a2 b1, X1 = a1 w2 - a2 w1, X2 = w1 b2 - w2 b1)
  have i1 : (m1 * b1 + m2 * b2) * (a1 ^ 2 + a2 ^ 2) = (a1 * m2 - a2 * m1) * (a1 * b2 - a2 * b1) := by
    linear_combination (a1 * b1 + a2 * b2) * h1
  have i2 : (m1 * w1 + m2 * w2) * (a1 ^ 2 + a2 ^ 2) = (a1 * m2 - a2 * m1) * (a1 * w2 - a2 * w1) := by
    linear_combination (a1 * w1 + a2 * w2) * h1
  have i3 : (n1 * a1 + n2 * a2) * (b1 ^ 2 + b2 ^ 2) = -((b1 * n2 - b2 * n1) * (a1 * b2 - a2 * b1)) := by
    linear_combination (a1 * b1 + a2 * b2) * h4
  have i4 : (n1 * w1 + n2 * w2) * (b1 ^ 2 + b2 ^ 2) = -((b1 * n2 - b2 * n1) * (w1 * b2 - w2 * b1)) := by
    linear_combination (b1 * w1 + b2 * w2) * h4
  have hA : 0 ≤ (a1 * b2 - a2 * b1) * (a1 * w2 - a2 * w1) := by
    have e1 : (a1 * m2 - a2 * m1) * (a1 * b2 - a2 * b1) ≤ 0 := by
      rw [← i1]; exact mul_nonpos_of_nonpos_of_nonneg h2 hd1.le
    have e2 : (a1 * m2 - a2 * m1) * (a1 * w2 - a2 * w1) < 0 := by
      rw [← i2]; exact mul_neg_of_neg_of_pos h3 hd1
    have hc : (a1 * m2 - a2 * m1) ≠ 0 := by
      intro hc; rw [hc, zero_mul] at e2; exact lt_irrefl _ e2
    have := mul_nonneg_of_nonpos_of_nonpos e1 e2.le
    have hc2 : 0 < (a1 * m2 - a2 * m1) ^ 2 := by positivity
    nlinarith
  have hB : 0 ≤ (a1 * b2 - a2 * b1) * (w1 * b2 - w2 * b1) := by
    have e1 : 0 ≤ (b1 * n2 - b2 * n1) * (a1 * b2 - a2 * b1) := by
      have : (n1 * a1 + n2 * a2) * (b1 ^ 2 + b2 ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h5 hd2.le
      linarith [i3]
    have e2 : 0 < (b1 * n2 - b2 * n1) * (w1 * b2 - w2 * b1) := by
      have : (n1 * w1 + n2 * w2) * (b1 ^ 2 + b2 ^ 2) < 0 := mul_neg_of_neg_of_pos h6 hd2
      linarith [i4]
    have hc : (b1 * n2 - b2 * n1) ≠ 0 := by
      intro hc; rw [hc, zero_mul] at e2; exact lt_irrefl _ e2
    have := mul_nonneg e1 e2.le
    have hc2 : 0 < (b1 * n2 - b2 * n1) ^ 2 := by positivity
    nlinarith
  have hL : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = s1 ^ 2 * s2 ^ 2 := by
    rw [hs1s, hs2s]; ring
  have hCS : -(s1 * s2) ≤ a1 * b1 + a2 * b2 := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1), mul_pos hs1p hs2p]
  have ea : (a1 * b2 - a2 * b1) * (a1 * w1 + a2 * w2) =
      (w1 * b2 - w2 * b1) * s1 ^ 2 + (a1 * w2 - a2 * w1) * (a1 * b1 + a2 * b2) := by rw [hs1s]; ring
  have eb : (a1 * b2 - a2 * b1) * (b1 * w1 + b2 * w2) =
      (w1 * b2 - w2 * b1) * (a1 * b1 + a2 * b2) + (a1 * w2 - a2 * w1) * s2 ^ 2 := by rw [hs2s]; ring
  by_cases hκ0 : a1 * b2 - a2 * b1 = 0
  · -- collinear neighbours: they lie on opposite sides and the two unit vectors cancel
    have hX1 : a1 * w2 - a2 * w1 ≠ 0 := by
      intro h0
      have : (m1 * w1 + m2 * w2) * (a1 ^ 2 + a2 ^ 2) = 0 := by rw [i2, h0, mul_zero]
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hX12 : 0 ≤ (a1 * w2 - a2 * w1) * (w1 * b2 - w2 * b1) := by
      have e : (a1 * w2 - a2 * w1) * (w1 * b2 - w2 * b1) = -((w1 * a2 - w2 * a1) * (w1 * b2 - w2 * b1)) := by ring
      rw [e]; linarith
    have hga : (w1 * b2 - w2 * b1) * s1 ^ 2 = -((a1 * w2 - a2 * w1) * (a1 * b1 + a2 * b2)) := by
      rw [hκ0, zero_mul] at ea; linarith
    have hg0 : a1 * b1 + a2 * b2 ≤ 0 := by
      have hX1p : 0 < (a1 * w2 - a2 * w1) ^ 2 := by positivity
      have h0 : 0 ≤ (a1 * w2 - a2 * w1) * (w1 * b2 - w2 * b1) * s1 ^ 2 := mul_nonneg hX12 (sq_nonneg _)
      have h1 : (a1 * w2 - a2 * w1) ^ 2 * (a1 * b1 + a2 * b2) =
          -((a1 * w2 - a2 * w1) * (w1 * b2 - w2 * b1) * s1 ^ 2) := by
        linear_combination (a1 * w2 - a2 * w1) * hga
      by_contra hcon
      push_neg at hcon
      have := mul_pos hX1p hcon
      linarith
    have hgs : a1 * b1 + a2 * b2 = -(s1 * s2) := by
      rw [hκ0] at hL
      have hprod : (a1 * b1 + a2 * b2 + s1 * s2) * (a1 * b1 + a2 * b2 - s1 * s2) = 0 := by
        linear_combination hL
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · have := mul_pos hs1p hs2p
        linarith
    have hbw : (b1 * w1 + b2 * w2) * s1 ^ 2 = (a1 * b1 + a2 * b2) * (a1 * w1 + a2 * w2) := by
      rw [hs1s]
      have : (b1 * w1 + b2 * w2) * (a1 ^ 2 + a2 ^ 2) - (a1 * b1 + a2 * b2) * (a1 * w1 + a2 * w2) =
          (a1 * b2 - a2 * b1) * (a1 * w2 - a2 * w1) := by ring
      rw [hκ0, zero_mul] at this; linarith
    rw [hgs] at hbw
    have hsum : s1 * ((b1 * w1 + b2 * w2) * s1 + (a1 * w1 + a2 * w2) * s2) = 0 := by linear_combination hbw
    have hz : (b1 * w1 + b2 * w2) * s1 + (a1 * w1 + a2 * w2) * s2 = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · linarith
      · exact h
    have e : (a1 * w1 + a2 * w2) / s1 + (b1 * w1 + b2 * w2) / s2 =
        ((b1 * w1 + b2 * w2) * s1 + (a1 * w1 + a2 * w2) * s2) / (s1 * s2) := by
      field_simp; ring
    rw [e, hz, zero_div]
  · have hκ2 : 0 < (a1 * b2 - a2 * b1) ^ 2 := by positivity
    have key : (a1 * b2 - a2 * b1) ^ 2 * ((a1 * w1 + a2 * w2) / s1 + (b1 * w1 + b2 * w2) / s2) =
        (s1 * s2 + (a1 * b1 + a2 * b2)) * ((a1 * b2 - a2 * b1) * (w1 * b2 - w2 * b1) / s2 +
          (a1 * b2 - a2 * b1) * (a1 * w2 - a2 * w1) / s1) := by
      have : (a1 * b2 - a2 * b1) ^ 2 * ((a1 * w1 + a2 * w2) / s1 + (b1 * w1 + b2 * w2) / s2) =
          (a1 * b2 - a2 * b1) * ((a1 * b2 - a2 * b1) * (a1 * w1 + a2 * w2)) / s1 +
            (a1 * b2 - a2 * b1) * ((a1 * b2 - a2 * b1) * (b1 * w1 + b2 * w2)) / s2 := by ring
      rw [this, ea, eb]
      field_simp
      ring
    have hr : 0 ≤ (s1 * s2 + (a1 * b1 + a2 * b2)) * ((a1 * b2 - a2 * b1) * (w1 * b2 - w2 * b1) / s2 +
        (a1 * b2 - a2 * b1) * (a1 * w2 - a2 * w1) / s1) := by
      apply mul_nonneg (by linarith)
      exact add_nonneg (div_nonneg hB hs2p.le) (div_nonneg hA hs1p.le)
    by_contra hT
    push_neg at hT
    have := mul_neg_of_pos_of_neg hκ2 hT
    linarith

end Thomson.StarTurn


/-! # The convex-turn inequality at a link vertex (Claude, 2026-12-11)

At a link vertex `a` of the star of `P`, with link neighbours `b1`, `b2` spanning supporting faces
`(P, b1, a)` (normal `n1`) and `(P, a, b2)` (normal `n2`), the other neighbour below each face plane, and
`b1`, `b2` weakly on opposite sides of the plane through `0, P, a`:
`Σ_j (1 + P·a - P·b_j - a·b_j) / (|P - b_j| |a - b_j|) ≥ 0`.
Proof: half-stereographic projection `Y(q) = (q - (P·q)P)/(1 - P·q)` to the tangent plane, coordinates in
a frame `(e1, e2)` of `P⊥`, and the planar lemma `turn2d`. -/

namespace Thomson.StarTurn
open Thomson.StarInst Thomson.StarInst7 Finset

def det3 (P x y : V3) : ℝ :=
  P 0 * (x 1 * y 2 - x 2 * y 1) + P 1 * (x 2 * y 0 - x 0 * y 2) + P 2 * (x 0 * y 1 - x 1 * y 0)

theorem frame_cross (P A x y : V3) (hP : dot3 P P = 1) (hA : dot3 A A = 1) :
    dot3 x (fe1 P A) * dot3 y (fe2 P A) - dot3 x (fe2 P A) * dot3 y (fe1 P A) =
      (1 - dot3 P A ^ 2) * det3 P x y := by
  simp only [dot3, Fin.sum_univ_three, fe1, fe2, det3] at hP hA ⊢
  linear_combination ((A 0)^2*(P 0)*(x 1)*(y 2) - (A 0)^2*(P 0)*(x 2)*(y 1) - (A 0)*(A 1)*(P 0)*(x 0)*(y 2) + (A 0)*(A 1)*(P 0)*(x 2)*(y 0) + (A 0)*(A 1)*(P 1)*(x 1)*(y 2) - (A 0)*(A 1)*(P 1)*(x 2)*(y 1) + (A 0)*(A 2)*(P 0)*(x 0)*(y 1) - (A 0)*(A 2)*(P 0)*(x 1)*(y 0) + (A 0)*(A 2)*(P 2)*(x 1)*(y 2) - (A 0)*(A 2)*(P 2)*(x 2)*(y 1) - (A 1)^2*(P 1)*(x 0)*(y 2) + (A 1)^2*(P 1)*(x 2)*(y 0) + (A 1)*(A 2)*(P 1)*(x 0)*(y 1) - (A 1)*(A 2)*(P 1)*(x 1)*(y 0) - (A 1)*(A 2)*(P 2)*(x 0)*(y 2) + (A 1)*(A 2)*(P 2)*(x 2)*(y 0) + (A 2)^2*(P 2)*(x 0)*(y 1) - (A 2)^2*(P 2)*(x 1)*(y 0)) * hP + ((P 0)*(x 1)*(y 2) - (P 0)*(x 2)*(y 1) - (P 1)*(x 0)*(y 2) + (P 1)*(x 2)*(y 0) + (P 2)*(x 0)*(y 1) - (P 2)*(x 1)*(y 0)) * hA

/-- `D(a, b) = 1 + P·a - P·b - a·b`. -/
noncomputable def Dt (P a b : V3) : ℝ := 1 + dot3 P a - dot3 P b - dot3 a b

set_option maxHeartbeats 4000000 in
/-- The convex-turn inequality in frame coordinates (pure real algebra). -/
theorem turn_scalar (x1 x2 y1 y2 z1 z2 m1 m2 k1 k2 u v1 v2 t1 t2 h1 h2 e1 e2 ρ c1 c2 q1 q2 g1 g2 : ℝ)
    (Faa : x1 * x1 + x2 * x2 = ρ * (1 - u * u))
    (Fab1 : x1 * y1 + x2 * y2 = ρ * (t1 - u * v1)) (Fab2 : x1 * z1 + x2 * z2 = ρ * (t2 - u * v2))
    (Fb1 : y1 * y1 + y2 * y2 = ρ * (1 - v1 * v1)) (Fb2 : z1 * z1 + z2 * z2 = ρ * (1 - v2 * v2))
    (Fn1a : m1 * x1 + m2 * x2 = ρ * (h1 - h1 * u)) (Fn1b1 : m1 * y1 + m2 * y2 = ρ * (h1 - h1 * v1))
    (Fn1b2 : m1 * z1 + m2 * z2 = ρ * (e1 - h1 * v2))
    (Fn2a : k1 * x1 + k2 * x2 = ρ * (h2 - h2 * u)) (Fn2b1 : k1 * y1 + k2 * y2 = ρ * (e2 - h2 * v1))
    (Fn2b2 : k1 * z1 + k2 * z2 = ρ * (h2 - h2 * v2))
    (C1 : x1 * y2 - x2 * y1 = ρ * g1) (C2 : x1 * z2 - x2 * z1 = ρ * g2)
    (f1o : e1 ≤ h1) (h1p : 0 < h1) (f2o : e2 ≤ h2) (h2p : 0 < h2)
    (hc1 : c1 ^ 2 = 2 - 2 * v1) (hc2 : c2 ^ 2 = 2 - 2 * v2) (hq1 : q1 ^ 2 = 2 - 2 * t1) (hq2 : q2 ^ 2 = 2 - 2 * t2)
    (hc1p : 0 < c1) (hc2p : 0 < c2) (hq1p : 0 < q1) (hq2p : 0 < q2)
    (hu : u < 1) (hv1 : v1 < 1) (hv2 : v2 < 1) (ht1 : t1 < 1) (ht2 : t2 < 1) (hρ : 0 < ρ)
    (hopp : g1 * g2 ≤ 0) :
    0 ≤ (1 + u - v1 - t1) / (c1 * q1) + (1 + u - v2 - t2) / (c2 * q2) := by
  have hu1 : 0 < 1 - u := by linarith only [hu]
  have hv1' : 0 < 1 - v1 := by linarith only [hv1]
  have hv2' : 0 < 1 - v2 := by linarith only [hv2]
  have hρ' : 0 < ρ := hρ
  -- L = sqrt (ρ(1-u)/2)
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = ρ * (1 - u) / 2 :=
    ⟨Real.sqrt (ρ * (1 - u) / 2), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  -- scaled planar vectors: d1 = α y - β x, d2 = α' z - β x, w = -β x
  have I1 : m1 * ((1 - u) * (1 - v2) * y1 - (1 - v1) * (1 - v2) * x1) +
      m2 * ((1 - u) * (1 - v2) * y2 - (1 - v1) * (1 - v2) * x2) = 0 := by
    linear_combination (1 - u) * (1 - v2) * Fn1b1 - (1 - v1) * (1 - v2) * Fn1a
  have I2 : m1 * ((1 - u) * (1 - v1) * z1 - (1 - v1) * (1 - v2) * x1) +
      m2 * ((1 - u) * (1 - v1) * z2 - (1 - v1) * (1 - v2) * x2) = (1 - u) * (1 - v1) * ρ * (e1 - h1) := by
    linear_combination (1 - u) * (1 - v1) * Fn1b2 - (1 - v1) * (1 - v2) * Fn1a
  have I3 : m1 * (-((1 - v1) * (1 - v2) * x1)) + m2 * (-((1 - v1) * (1 - v2) * x2)) =
      -((1 - v1) * (1 - v2) * ρ * (h1 * (1 - u))) := by
    linear_combination (-((1 - v1) * (1 - v2))) * Fn1a
  have I4 : k1 * ((1 - u) * (1 - v1) * z1 - (1 - v1) * (1 - v2) * x1) +
      k2 * ((1 - u) * (1 - v1) * z2 - (1 - v1) * (1 - v2) * x2) = 0 := by
    linear_combination (1 - u) * (1 - v1) * Fn2b2 - (1 - v1) * (1 - v2) * Fn2a
  have I5 : k1 * ((1 - u) * (1 - v2) * y1 - (1 - v1) * (1 - v2) * x1) +
      k2 * ((1 - u) * (1 - v2) * y2 - (1 - v1) * (1 - v2) * x2) = (1 - u) * (1 - v2) * ρ * (e2 - h2) := by
    linear_combination (1 - u) * (1 - v2) * Fn2b1 - (1 - v1) * (1 - v2) * Fn2a
  have I6 : k1 * (-((1 - v1) * (1 - v2) * x1)) + k2 * (-((1 - v1) * (1 - v2) * x2)) =
      -((1 - v1) * (1 - v2) * ρ * (h2 * (1 - u))) := by
    linear_combination (-((1 - v1) * (1 - v2))) * Fn2a
  have I7a : (-((1 - v1) * (1 - v2) * x1)) * ((1 - u) * (1 - v2) * y2 - (1 - v1) * (1 - v2) * x2) -
      (-((1 - v1) * (1 - v2) * x2)) * ((1 - u) * (1 - v2) * y1 - (1 - v1) * (1 - v2) * x1) =
      -((1 - v1) * (1 - v2) * ((1 - u) * (1 - v2)) * (ρ * g1)) := by
    linear_combination (-((1 - v1) * (1 - v2) * ((1 - u) * (1 - v2)))) * C1
  have I7b : (-((1 - v1) * (1 - v2) * x1)) * ((1 - u) * (1 - v1) * z2 - (1 - v1) * (1 - v2) * x2) -
      (-((1 - v1) * (1 - v2) * x2)) * ((1 - u) * (1 - v1) * z1 - (1 - v1) * (1 - v2) * x1) =
      -((1 - v1) * (1 - v2) * ((1 - u) * (1 - v1)) * (ρ * g2)) := by
    linear_combination (-((1 - v1) * (1 - v2) * ((1 - u) * (1 - v1)))) * C2
  have I8a : ((1 - u) * (1 - v2) * y1 - (1 - v1) * (1 - v2) * x1) ^ 2 +
      ((1 - u) * (1 - v2) * y2 - (1 - v1) * (1 - v2) * x2) ^ 2 =
      (1 - v2) ^ 2 * ρ * (1 - u) * (1 - v1) * (2 - 2 * t1) := by
    linear_combination ((1 - u) * (1 - v2)) ^ 2 * Fb1 - 2 * ((1 - u) * (1 - v2)) * ((1 - v1) * (1 - v2)) * Fab1 +
      ((1 - v1) * (1 - v2)) ^ 2 * Faa
  have I8b : ((1 - u) * (1 - v1) * z1 - (1 - v1) * (1 - v2) * x1) ^ 2 +
      ((1 - u) * (1 - v1) * z2 - (1 - v1) * (1 - v2) * x2) ^ 2 =
      (1 - v1) ^ 2 * ρ * (1 - u) * (1 - v2) * (2 - 2 * t2) := by
    linear_combination ((1 - u) * (1 - v1)) ^ 2 * Fb2 - 2 * ((1 - u) * (1 - v1)) * ((1 - v1) * (1 - v2)) * Fab2 +
      ((1 - v1) * (1 - v2)) ^ 2 * Faa
  have I9a : ((1 - u) * (1 - v2) * y1 - (1 - v1) * (1 - v2) * x1) * (-((1 - v1) * (1 - v2) * x1)) +
      ((1 - u) * (1 - v2) * y2 - (1 - v1) * (1 - v2) * x2) * (-((1 - v1) * (1 - v2) * x2)) =
      (1 - u) * (1 - v1) * (1 - v2) ^ 2 * ρ * (1 + u - v1 - t1) := by
    linear_combination (-((1 - u) * (1 - v2) * ((1 - v1) * (1 - v2)))) * Fab1 + ((1 - v1) * (1 - v2)) ^ 2 * Faa
  have I9b : ((1 - u) * (1 - v1) * z1 - (1 - v1) * (1 - v2) * x1) * (-((1 - v1) * (1 - v2) * x1)) +
      ((1 - u) * (1 - v1) * z2 - (1 - v1) * (1 - v2) * x2) * (-((1 - v1) * (1 - v2) * x2)) =
      (1 - u) * (1 - v2) * (1 - v1) ^ 2 * ρ * (1 + u - v2 - t2) := by
    linear_combination (-((1 - u) * (1 - v1) * ((1 - v1) * (1 - v2)))) * Fab2 + ((1 - v1) * (1 - v2)) ^ 2 * Faa
  have ht1' : 0 < 2 - 2 * t1 := by linarith only [ht1]
  have ht2' : 0 < 2 - 2 * t2 := by linarith only [ht2]
  have key := turn2d ((1 - u) * (1 - v2) * y1 - (1 - v1) * (1 - v2) * x1)
    ((1 - u) * (1 - v2) * y2 - (1 - v1) * (1 - v2) * x2)
    ((1 - u) * (1 - v1) * z1 - (1 - v1) * (1 - v2) * x1)
    ((1 - u) * (1 - v1) * z2 - (1 - v1) * (1 - v2) * x2)
    (-((1 - v1) * (1 - v2) * x1)) (-((1 - v1) * (1 - v2) * x2))
    m1 m2 k1 k2 ((1 - v2) * L * c1 * q1) ((1 - v1) * L * c2 * q2)
    (by rw [I8a]; exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hv2' 2) hρ') hu1) hv1') ht1')
    (by rw [I8b]; exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hv1' 2) hρ') hu1) hv2') ht2')
    (mul_pos (mul_pos (mul_pos hv2' hL) hc1p) hq1p) (mul_pos (mul_pos (mul_pos hv1' hL) hc2p) hq2p)
    (by rw [I8a, mul_pow, mul_pow, mul_pow, hL2, hc1, hq1]; ring)
    (by rw [I8b, mul_pow, mul_pow, mul_pow, hL2, hc2, hq2]; ring)
    I1 (by rw [I2]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos hu1 hv1') hρ').le (sub_nonpos.mpr f1o))
    (by rw [I3]; exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos hv1' hv2') hρ') (mul_pos h1p hu1)))
    I4 (by rw [I5]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos hu1 hv2') hρ').le (sub_nonpos.mpr f2o))
    (by rw [I6]; exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos hv1' hv2') hρ') (mul_pos h2p hu1)))
    (by
      rw [I7a, I7b]
      have : 0 ≤ ((1 - v1) * (1 - v2) * ((1 - u) * (1 - v2))) * ((1 - v1) * (1 - v2) * ((1 - u) * (1 - v1))) * ρ ^ 2 :=
        (mul_pos (mul_pos (mul_pos (mul_pos hv1' hv2') (mul_pos hu1 hv2')) (mul_pos (mul_pos hv1' hv2') (mul_pos hu1 hv1')))
          (pow_pos hρ' 2)).le
      have h := mul_nonpos_of_nonneg_of_nonpos this hopp
      linarith only [h])
  rw [I9a, I9b] at key
  have Γp : 0 < (1 - u) * (1 - v1) * (1 - v2) * ρ / L := div_pos (mul_pos (mul_pos (mul_pos hu1 hv1') hv2') hρ') hL
  have nz1 := hv2'.ne'
  have nz2 := hv1'.ne'
  have nz3 := hL.ne'
  have nz4 := hc1p.ne'
  have nz5 := hq1p.ne'
  have nz6 := hc2p.ne'
  have nz7 := hq2p.ne'
  have e1' : (1 - u) * (1 - v1) * (1 - v2) ^ 2 * ρ * (1 + u - v1 - t1) / ((1 - v2) * L * c1 * q1) =
      (1 - u) * (1 - v1) * (1 - v2) * ρ / L * ((1 + u - v1 - t1) / (c1 * q1)) := by
    field_simp
  have e2' : (1 - u) * (1 - v2) * (1 - v1) ^ 2 * ρ * (1 + u - v2 - t2) / ((1 - v1) * L * c2 * q2) =
      (1 - u) * (1 - v1) * (1 - v2) * ρ / L * ((1 + u - v2 - t2) / (c2 * q2)) := by
    field_simp
  rw [e1', e2', ← mul_add] at key
  by_contra hneg
  push_neg at hneg
  have hfin := mul_neg_of_pos_of_neg Γp hneg
  linarith only [hfin, key]


set_option maxHeartbeats 1000000 in
theorem turn_geom (P a b1 b2 n1 n2 : V3) (hP : dot3 P P = 1) (ha : dot3 a a = 1) (hb1 : dot3 b1 b1 = 1)
    (hb2 : dot3 b2 b2 = 1)
    (hu : dot3 P a < 1) (hv1 : dot3 P b1 < 1) (hv2 : dot3 P b2 < 1) (ht1 : dot3 a b1 < 1) (ht2 : dot3 a b2 < 1)
    (f1a : dot3 n1 a = dot3 n1 P) (f1b : dot3 n1 b1 = dot3 n1 P) (f1o : dot3 n1 b2 ≤ dot3 n1 P) (h1p : 0 < dot3 n1 P)
    (f2a : dot3 n2 a = dot3 n2 P) (f2b : dot3 n2 b2 = dot3 n2 P) (f2o : dot3 n2 b1 ≤ dot3 n2 P) (h2p : 0 < dot3 n2 P)
    (hopp : det3 P a b1 * det3 P a b2 ≤ 0) :
    0 ≤ Dt P a b1 / (chd P b1 * chd a b1) + Dt P a b2 / (chd P b2 * chd a b2) := by
  obtain ⟨A, hA, hρ⟩ := exists_frame P hP
  have FD : ∀ x y : V3, dot3 x (fe1 P A) * dot3 y (fe1 P A) + dot3 x (fe2 P A) * dot3 y (fe2 P A) =
      (1 - dot3 P A ^ 2) * (dot3 x y - dot3 x P * dot3 y P) := fun x y => frame_dot3 P A x y hP hA
  have cm : ∀ x y : V3, dot3 x y = dot3 y x := dot3_comm
  have Faa := FD a a
  have Fab1 := FD a b1
  have Fab2 := FD a b2
  have Fb1 := FD b1 b1
  have Fb2 := FD b2 b2
  have Fn1a := FD n1 a
  have Fn1b1 := FD n1 b1
  have Fn1b2 := FD n1 b2
  have Fn2a := FD n2 a
  have Fn2b1 := FD n2 b1
  have Fn2b2 := FD n2 b2
  rw [ha, cm a P] at Faa
  rw [cm a P, cm b1 P] at Fab1
  rw [cm a P, cm b2 P] at Fab2
  rw [hb1, cm b1 P] at Fb1
  rw [hb2, cm b2 P] at Fb2
  rw [f1a, cm a P, cm n1 P] at Fn1a
  rw [f1b, cm b1 P, cm n1 P] at Fn1b1
  rw [cm b2 P, cm n1 P] at Fn1b2
  rw [f2a, cm a P, cm n2 P] at Fn2a
  rw [f2b, cm b2 P, cm n2 P] at Fn2b2
  rw [cm b1 P, cm n2 P] at Fn2b1
  rw [cm n1 P] at f1o h1p
  rw [cm n2 P] at f2o h2p
  unfold Dt
  exact turn_scalar (dot3 a (fe1 P A)) (dot3 a (fe2 P A)) (dot3 b1 (fe1 P A)) (dot3 b1 (fe2 P A))
    (dot3 b2 (fe1 P A)) (dot3 b2 (fe2 P A)) (dot3 n1 (fe1 P A)) (dot3 n1 (fe2 P A)) (dot3 n2 (fe1 P A))
    (dot3 n2 (fe2 P A)) (dot3 P a) (dot3 P b1) (dot3 P b2) (dot3 a b1) (dot3 a b2) (dot3 P n1) (dot3 P n2)
    (dot3 n1 b2) (dot3 n2 b1) (1 - dot3 P A ^ 2) (chd P b1) (chd P b2) (chd a b1) (chd a b2)
    (det3 P a b1) (det3 P a b2)
    (by linarith only [Faa]) (by linarith only [Fab1]) (by linarith only [Fab2]) (by linarith only [Fb1]) (by linarith only [Fb2])
    (by linarith only [Fn1a]) (by linarith only [Fn1b1]) (by linarith only [Fn1b2]) (by linarith only [Fn2a]) (by linarith only [Fn2b1])
    (by linarith only [Fn2b2]) (frame_cross P A a b1 hP hA) (frame_cross P A a b2 hP hA)
    f1o h1p f2o h2p (chd_sq P b1 hv1.le) (chd_sq P b2 hv2.le) (chd_sq a b1 ht1.le) (chd_sq a b2 ht2.le)
    (chd_pos P b1 hv1) (chd_pos P b2 hv2) (chd_pos a b1 ht1) (chd_pos a b2 ht2) hu hv1 hv2 ht1 ht2 hρ hopp

end Thomson.StarTurn

/-! # Two faces on one side of the plane `0, P, a` share an interior direction (Claude, 2026-12-11)

If `b1` and `b2` lie strictly on the same side of the plane through `0, P, a`, an explicit vector `Y`
lies in the open cones of both `(P, a, b1)` and `(P, a, b2)`. With the uniqueness of the face whose open
cone contains a direction (part of `physical`), this gives the opposite-sides hypothesis of `turn_geom`. -/

namespace Thomson.StarTurn
open Thomson.StarInst

/-- `P × a`. -/
def crs (P a : V3) : V3 := ![P 1 * a 2 - P 2 * a 1, P 2 * a 0 - P 0 * a 2, P 0 * a 1 - P 1 * a 0]

theorem dot3_exp (x y : V3) : dot3 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dot3, Fin.sum_univ_three]

/-- Lagrange's identity, componentwise. -/
theorem lagrange_gen (P a b : V3) (k : Fin 3) :
    (dot3 P P * dot3 a a - dot3 P a ^ 2) * b k =
      (dot3 a a * dot3 P b - dot3 P a * dot3 a b) * P k + (dot3 P P * dot3 a b - dot3 P a * dot3 P b) * a k +
      det3 P a b * crs P a k := by
  simp only [dot3_exp, det3]
  fin_cases k <;> simp [crs] <;> ring

/-- Same side ⇒ a common positive direction. -/
theorem same_side_cone (P a b1 b2 : V3) (hP : dot3 P P = 1) (ha : dot3 a a = 1) (hΔ : dot3 P a ^ 2 < 1)
    (hpos : 0 < det3 P a b1 * det3 P a b2) :
    ∃ Y : V3, (∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ k, Y k = A * P k + B * a k + C * b1 k) ∧
      (∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ k, Y k = A * P k + B * a k + C * b2 k) := by
  obtain ⟨g, hg⟩ : ∃ g, dot3 P a = g := ⟨_, rfl⟩
  obtain ⟨γ1, h1⟩ : ∃ γ, det3 P a b1 = γ := ⟨_, rfl⟩
  obtain ⟨γ2, h2⟩ : ∃ γ, det3 P a b2 = γ := ⟨_, rfl⟩
  rw [hg] at hΔ
  rw [h1, h2] at hpos
  obtain ⟨X1, hX1⟩ : ∃ X, X = γ1 ^ 2 * (dot3 P b2 - g * dot3 a b2) - γ1 * γ2 * (dot3 P b1 - g * dot3 a b1) :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = γ1 ^ 2 * (dot3 a b2 - g * dot3 P b2) - γ1 * γ2 * (dot3 a b1 - g * dot3 P b1) :=
    ⟨_, rfl⟩
  have hΔ' : 0 < 1 - g ^ 2 := by linarith
  have hγ1 : γ1 ≠ 0 := by rintro rfl; simp at hpos
  have hγ1s : 0 < γ1 ^ 2 := by positivity
  have n1 := neg_abs_le X1
  have n2 := neg_abs_le X2
  have p1 := le_abs_self X1
  have p2 := le_abs_self X2
  refine ⟨fun k => (1 + |X1| + |X2| + X1) * P k + (1 + |X1| + |X2| + X2) * a k + (2 * (γ1 * γ2) * (1 - g ^ 2)) * b1 k,
    ⟨1 + |X1| + |X2| + X1, 1 + |X1| + |X2| + X2, 2 * (γ1 * γ2) * (1 - g ^ 2), by linarith, by linarith,
      mul_pos (mul_pos two_pos hpos) hΔ', fun k => rfl⟩,
    ⟨1 + |X1| + |X2| - X1, 1 + |X1| + |X2| - X2, 2 * γ1 ^ 2 * (1 - g ^ 2), by linarith, by linarith,
      mul_pos (mul_pos two_pos hγ1s) hΔ', ?_⟩⟩
  intro k
  have L1 := lagrange_gen P a b1 k
  have L2 := lagrange_gen P a b2 k
  rw [hP, ha, hg, h1] at L1
  rw [hP, ha, hg, h2] at L2
  dsimp only
  linear_combination (2 * γ1 * γ2) * L1 - (2 * γ1 ^ 2) * L2 + (2 * P k) * hX1 + (2 * a k) * hX2

end Thomson.StarTurn


/-! # One-variable polynomial certificates (Claude, 2026-12-11)

Polynomials as coefficient lists (Horner), exact rational operations with evaluation lemmas, Taylor shift,
and a sound cell test: on `|x - m| ≤ h`, `p(x) ≥ q₀ - Σ_{k≥1} |q_k| h^k` for the Taylor coefficients `q`
of `p` at `m`. A list of cells covering an interval certifies `p ≥ 0` there. Kernel-checkable (`decide`). -/

namespace Thomson.Recip

noncomputable def pev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: c, x => (a : ℝ) + x * pev c x

def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (s : ℚ) (p : List ℚ) : List ℚ := p.map (fun a => s * a)

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

def pcomp : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, g => padd [a] (pmul g (pcomp p g))

/-- Taylor coefficients at `m`: `p(x) = shift p m (x - m)`. -/
def shift : List ℚ → ℚ → List ℚ
  | [], _ => []
  | a :: p, m => padd (padd [a] (pscale m (shift p m))) (0 :: shift p m)

/-- `Σ |c_k| h^k`. -/
def absB : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: c, h => |a| + h * absB c h

def lowerB : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: c, h => a - h * absB c h

theorem pev_padd : ∀ (p q : List ℚ) (x : ℝ), pev (padd p q) x = pev p x + pev q x
  | [], q, x => by simp [padd, pev]
  | a :: p, [], x => by simp [padd, pev]
  | a :: p, b :: q, x => by simp only [padd, pev, pev_padd p q x]; push_cast; ring

theorem pev_pscale (s : ℚ) : ∀ (p : List ℚ) (x : ℝ), pev (pscale s p) x = s * pev p x
  | [], x => by simp [pscale, pev]
  | a :: p, x => by
    have := pev_pscale s p x
    simp only [pscale, List.map_cons, pev] at this ⊢
    rw [this]; push_cast; ring

theorem pev_pmul : ∀ (p q : List ℚ) (x : ℝ), pev (pmul p q) x = pev p x * pev q x
  | [], q, x => by simp [pmul, pev]
  | a :: p, q, x => by
    simp only [pmul, pev_padd, pev_pscale, pev, pev_pmul p q x]; push_cast; ring

theorem pev_pcomp : ∀ (p g : List ℚ) (x : ℝ), pev (pcomp p g) x = pev p (pev g x)
  | [], g, x => by simp [pcomp, pev]
  | a :: p, g, x => by
    simp only [pcomp, pev_padd, pev_pmul, pev_pcomp p g x, pev]; push_cast; ring

theorem pev_shift (m : ℚ) : ∀ (p : List ℚ) (x : ℝ), pev (shift p m) (x - m) = pev p x
  | [], x => by simp [shift, pev]
  | a :: p, x => by
    simp only [shift, pev_padd, pev_pscale, pev, pev_shift m p x]; push_cast; ring

theorem abs_pev_le : ∀ (c : List ℚ) (h : ℚ) (y : ℝ), 0 ≤ h → |y| ≤ h → |pev c y| ≤ absB c h
  | [], h, y, _, _ => by simp [pev, absB]
  | a :: c, h, y, h0, hy => by
    have ih := abs_pev_le c h y h0 hy
    simp only [pev, absB]
    push_cast
    calc |(a : ℝ) + y * pev c y| ≤ |(a : ℝ)| + |y| * |pev c y| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a : ℝ)| + (h : ℝ) * (absB c h : ℝ) := by
          have : |y| * |pev c y| ≤ (h : ℝ) * (absB c h : ℝ) :=
            mul_le_mul hy ih (abs_nonneg _) (by exact_mod_cast h0)
          linarith

theorem lowerB_le (c : List ℚ) (h : ℚ) (y : ℝ) (h0 : 0 ≤ h) (hy : |y| ≤ h) : (lowerB c h : ℝ) ≤ pev c y := by
  cases c with
  | nil => simp [lowerB, pev]
  | cons a c =>
    have := abs_pev_le c h y h0 hy
    simp only [lowerB, pev]
    push_cast
    have h2 : |y * pev c y| ≤ (h : ℝ) * (absB c h : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hy this (abs_nonneg _) (by exact_mod_cast h0)
    linarith [neg_abs_le (y * pev c y)]

/-- Cell test at centre `m`, half-width `h`. -/
def cellOK (p : List ℚ) (m h : ℚ) : Bool := decide (0 ≤ h) && decide (0 ≤ lowerB (shift p m) h)

theorem cellOK_sound (p : List ℚ) (m h : ℚ) (hc : cellOK p m h = true) (x : ℝ)
    (hx : |x - m| ≤ h) : 0 ≤ pev p x := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [← pev_shift m p x]
  have := lowerB_le (shift p m) h (x - m) hc.1 hx
  have h0 : (0 : ℝ) ≤ lowerB (shift p m) h := by exact_mod_cast hc.2
  linarith

/-- A chain of cells `(m, h)` covering `[lo, hi]` (each cell starts where the previous one ends). -/
def coverOK (p : List ℚ) : ℚ → ℚ → List (ℚ × ℚ) → Bool
  | lo, hi, [] => decide (hi < lo)
  | lo, hi, (m, h) :: cs => cellOK p m h && decide (m - h ≤ lo) && coverOK p (m + h) hi cs

theorem coverOK_sound (p : List ℚ) : ∀ (cs : List (ℚ × ℚ)) (lo hi : ℚ), coverOK p lo hi cs = true →
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → 0 ≤ pev p x
  | [], lo, hi, hc, x, h1, h2 => by
    simp only [coverOK, decide_eq_true_eq] at hc
    have : (hi : ℝ) < lo := by exact_mod_cast hc
    linarith
  | (m, h) :: cs, lo, hi, hc, x, h1, h2 => by
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hcell, hlo⟩, hrest⟩ := hc
    by_cases hx : x ≤ (m : ℝ) + h
    · apply cellOK_sound p m h hcell x
      have hh : (0 : ℝ) ≤ h := by
        simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hcell; exact_mod_cast hcell.1
      have : ((m : ℝ) - h) ≤ lo := by exact_mod_cast hlo
      rw [abs_le]; constructor <;> linarith
    · push_neg at hx
      exact coverOK_sound p cs (m + h) hi hrest x (by push_cast; linarith) h2

end Thomson.Recip


/-! # The reciprocal-product bound for the convex-turn rows (Claude, 2026-12-11)

`F x = 1 / sqrt (2 - 2x)` on `[c - r, c + r]`. With Chebyshev partial sums `g_n` of a rational coefficient
list `ch` in the variable `y = (x - c)/r`, one-variable cell certificates (in `s = sqrt (2 - 2x)`) give
`|F x - g_n y| ≤ E_n`. Then for `Q(y, z) = Σ q_ij T_i(y) T_j(z)` whose index list is `{i + j ≤ d}`,
`|Q - F v F t| ≤ Σ |q_ij - ĉ_i ĉ_j| + Σ_i |ĉ_i| E_{d-i} + E_d G`, and so
`D F(v) F(t) ≤ D Q + e` whenever `|D| ≤ A` and that bound times `A` is at most `e`.
Uses `Thomson.Sem.cheb`, `cheb_abs_le` and the polynomial cells of `RecipPoly`. -/

namespace Thomson.Recip
open Thomson.Sem

def chebP : ℕ → List ℚ
  | 0 => [1]
  | 1 => [0, 1]
  | n + 2 => padd (pmul [0, 2] (chebP (n + 1))) (pscale (-1) (chebP n))

theorem pev_chebP : ∀ (n : ℕ) (y : ℝ), pev (chebP n) y = cheb n y
  | 0, y => by simp [chebP, pev, cheb]
  | 1, y => by simp [chebP, pev, cheb]
  | n + 2, y => by
    rw [chebP, pev_padd, pev_pmul, pev_pscale, pev_chebP (n + 1) y, pev_chebP n y]
    simp only [pev, cheb]; push_cast; ring

/-- Chebyshev partial sum `Σ_{j ≤ n} ch_j T_j(y)`. -/
noncomputable def gS (ch : List ℚ) (n : ℕ) (y : ℝ) : ℝ :=
  ((List.range (n + 1)).map (fun j => (ch.getD j 0 : ℝ) * cheb j y)).sum

def gL (ch : List ℚ) (L : List ℕ) : List ℚ := L.foldr (fun j acc => padd (pscale (ch.getD j 0) (chebP j)) acc) []

theorem pev_gL (ch : List ℚ) (y : ℝ) : ∀ L : List ℕ, pev (gL ch L) y = (L.map (fun j => (ch.getD j 0 : ℝ) * cheb j y)).sum
  | [] => by simp [gL, pev]
  | j :: L => by
    have ih := pev_gL ch y L
    simp only [gL, List.foldr_cons] at ih ⊢
    rw [pev_padd, pev_pscale, pev_chebP, ih]; simp

def gP (ch : List ℚ) (n : ℕ) : List ℚ := gL ch (List.range (n + 1))

theorem pev_gP (ch : List ℚ) (n : ℕ) (y : ℝ) : pev (gP ch n) y = gS ch n y := pev_gL ch y _

def ysP (c r : ℚ) : List ℚ := [(1 - c) / r, 0, -1 / (2 * r)]

/-- `E s + σ (1 - s g_n(y(s)))`. -/
def errP (ch : List ℚ) (n : ℕ) (c r E σ : ℚ) : List ℚ :=
  padd [0, E] (pscale σ (padd [1] (pscale (-1) (pmul [0, 1] (pcomp (gP ch n) (ysP c r))))))

def oneOK (ch : List ℚ) (n : ℕ) (c r E slo shi : ℚ) (cp cm : List (ℚ × ℚ)) : Bool :=
  decide (0 < slo) && decide (0 < r) && decide (slo * slo ≤ 2 - 2 * (c + r)) &&
    decide (2 - 2 * (c - r) ≤ shi * shi) && decide (0 ≤ shi) &&
    coverOK (errP ch n c r E 1) slo shi cp && coverOK (errP ch n c r E (-1)) slo shi cm

noncomputable def Fr (x : ℝ) : ℝ := 1 / Real.sqrt (2 - 2 * x)

theorem one_dim (ch : List ℚ) (n : ℕ) (c r E slo shi : ℚ) (cp cm : List (ℚ × ℚ))
    (hok : oneOK ch n c r E slo shi cp cm = true) (x : ℝ) (hx1 : (c : ℝ) - r ≤ x) (hx2 : x ≤ (c : ℝ) + r) :
    |Fr x - gS ch n ((x - c) / r)| ≤ E := by
  simp only [oneOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hslo, hr⟩, hlo⟩, hhi⟩, hshi⟩, hcp⟩, hcm⟩ := hok
  have hslo' : (0 : ℝ) < slo := by exact_mod_cast hslo
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := hr'.ne'
  have hlo' : (slo : ℝ) * slo ≤ 2 - 2 * ((c : ℝ) + r) := by exact_mod_cast hlo
  have hhi' : 2 - 2 * ((c : ℝ) - r) ≤ (shi : ℝ) * shi := by exact_mod_cast hhi
  have hshi' : (0 : ℝ) ≤ shi := by exact_mod_cast hshi
  have hpos : 0 ≤ 2 - 2 * x := by nlinarith [mul_self_nonneg (slo : ℝ)]
  have hs2 : Real.sqrt (2 - 2 * x) * Real.sqrt (2 - 2 * x) = 2 - 2 * x := Real.mul_self_sqrt hpos
  have hs1 : (slo : ℝ) ≤ Real.sqrt (2 - 2 * x) := by
    rw [← Real.sqrt_mul_self hslo'.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hs3 : Real.sqrt (2 - 2 * x) ≤ shi := by
    rw [← Real.sqrt_mul_self hshi']; exact Real.sqrt_le_sqrt (by linarith)
  have hsp : 0 < Real.sqrt (2 - 2 * x) := lt_of_lt_of_le hslo' hs1
  have hF : Fr x = 1 / Real.sqrt (2 - 2 * x) := rfl
  rw [hF]
  generalize Real.sqrt (2 - 2 * x) = s at hs2 hs1 hs3 hsp ⊢
  have hs0 : s ≠ 0 := hsp.ne'
  have hx : x = 1 - s * s / 2 := by linarith
  have hy : pev (ysP c r) s = (x - c) / r := by
    simp only [ysP, pev]; push_cast; rw [hx]
    first | ring | (field_simp; ring)
  have key : ∀ σ : ℚ, pev (errP ch n c r E σ) s = E * s + σ * (1 - s * gS ch n ((x - c) / r)) := by
    intro σ
    simp only [errP, pev_padd, pev_pscale, pev_pmul, pev_pcomp, hy, pev_gP]
    simp only [pev]; push_cast; ring
  have h1 := coverOK_sound _ cp slo shi hcp s hs1 hs3
  have h2 := coverOK_sound _ cm slo shi hcm s hs1 hs3
  rw [key] at h1 h2
  push_cast at h1 h2
  have e : 1 / s - gS ch n ((x - c) / r) = (1 - s * gS ch n ((x - c) / r)) / s := by
    first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [sub_div, mul_comm s, mul_div_assoc, div_self hs0, mul_one])
  rw [e, abs_le, le_div_iff₀ hsp, div_le_iff₀ hsp]
  constructor <;> linarith

/-! ## Two variables -/

noncomputable def Qv (cq : List ((ℕ × ℕ) × ℚ)) (y z : ℝ) : ℝ :=
  (cq.map (fun t => (t.2 : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum

def hatIdx (d : ℕ) : List (ℕ × ℕ) := (List.range (d + 1)).flatMap (fun i => (List.range (d + 1 - i)).map (fun j => (i, j)))

def mism (ch : List ℚ) (cq : List ((ℕ × ℕ) × ℚ)) : ℚ :=
  (cq.map (fun t => |t.2 - ch.getD t.1.1 0 * ch.getD t.1.2 0|)).sum

theorem abs_sum_le {α : Type*} (f : α → ℝ) (g : α → ℝ) : ∀ L : List α, (∀ a ∈ L, |f a| ≤ g a) →
    |(L.map f).sum| ≤ (L.map g).sum
  | [], _ => by simp
  | a :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := abs_sum_le f g L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem sum_flatMap_map {α β : Type*} (g : α → List β) (h : β → ℝ) : ∀ L : List α,
    ((L.flatMap g).map h).sum = (L.map (fun a => ((g a).map h).sum)).sum
  | [] => by simp
  | a :: L => by simp [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap_map g h L]

theorem sum_map_mul_left' {α : Type*} (a : ℝ) (f : α → ℝ) : ∀ L : List α,
    (L.map (fun b => a * f b)).sum = a * (L.map f).sum
  | [] => by simp
  | b :: L => by simp [sum_map_mul_left' a f L]; ring

theorem hat_sum (ch : List ℚ) (d : ℕ) (cq : List ((ℕ × ℕ) × ℚ)) (hidx : cq.map Prod.fst = hatIdx d) (y z : ℝ) :
    (cq.map (fun t => ((ch.getD t.1.1 0 * ch.getD t.1.2 0 : ℚ) : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum =
      ((List.range (d + 1)).map (fun i => (ch.getD i 0 : ℝ) * cheb i y * gS ch (d - i) z)).sum := by
  have e1 : (cq.map (fun t => ((ch.getD t.1.1 0 * ch.getD t.1.2 0 : ℚ) : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))) =
      ((cq.map Prod.fst).map (fun p => ((ch.getD p.1 0 * ch.getD p.2 0 : ℚ) : ℝ) * (cheb p.1 y * cheb p.2 z))) := by
    rw [List.map_map]; rfl
  rw [e1, hidx, hatIdx, sum_flatMap_map]
  apply sum_map_congr; intro i hi
  rw [List.mem_range] at hi
  rw [List.map_map]
  have e2 : d + 1 - i = d - i + 1 := by omega
  rw [e2, gS, ← sum_map_mul_left']
  apply sum_map_congr; intro j _
  simp only [Function.comp_apply, Function.comp]; push_cast; ring

theorem gS_eq (ch : List ℚ) (d : ℕ) (y : ℝ) :
    ((List.range (d + 1)).map (fun i => (ch.getD i 0 : ℝ) * cheb i y)).sum = gS ch d y := rfl

/-- The reciprocal-product bound, as a sum. -/
def bnd (ch Es : List ℚ) (G : ℚ) (d : ℕ) (cq : List ((ℕ × ℕ) × ℚ)) : ℚ :=
  mism ch cq + ((List.range (d + 1)).map (fun i => |ch.getD i 0| * Es.getD (d - i) 0)).sum + Es.getD d 0 * G

theorem cast_sum' {α : Type*} (f : α → ℚ) : ∀ L : List α, (((L.map f).sum : ℚ) : ℝ) = (L.map (fun a => (f a : ℝ))).sum
  | [] => by simp
  | a :: L => by simp [cast_sum' f L]

theorem sum_map_sub' {α : Type*} (f g : α → ℝ) : ∀ L : List α,
    (L.map (fun a => f a - g a)).sum = (L.map f).sum - (L.map g).sum
  | [] => by simp
  | a :: L => by simp [sum_map_sub' f g L]; ring

theorem sum_map_mul_right' {α : Type*} (a : ℝ) (f : α → ℝ) : ∀ L : List α,
    (L.map f).sum * a = (L.map (fun b => f b * a)).sum
  | [] => by simp
  | b :: L => by simp [← sum_map_mul_right' a f L]; ring

theorem two_dim (ch Es : List ℚ) (G : ℚ) (d : ℕ) (cq : List ((ℕ × ℕ) × ℚ)) (hidx : cq.map Prod.fst = hatIdx d)
    (y z Fv Ft : ℝ) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hv : |Fv - gS ch d y| ≤ Es.getD d 0) (ht : ∀ n ≤ d, |Ft - gS ch n z| ≤ Es.getD n 0) (hG : |Ft| ≤ G) :
    |Qv cq y z - Fv * Ft| ≤ bnd ch Es G d cq := by
  have a1 : (cq.map (fun t => (((t.2 - ch.getD t.1.1 0 * ch.getD t.1.2 0 : ℚ)) : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum =
      Qv cq y z - (cq.map (fun t => ((ch.getD t.1.1 0 * ch.getD t.1.2 0 : ℚ) : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum := by
    unfold Qv
    rw [← sum_map_sub']
    apply sum_map_congr; intro t _; push_cast; ring
  have a2 : ((List.range (d + 1)).map (fun i => (ch.getD i 0 : ℝ) * cheb i y * (gS ch (d - i) z - Ft))).sum =
      ((List.range (d + 1)).map (fun i => (ch.getD i 0 : ℝ) * cheb i y * gS ch (d - i) z)).sum - gS ch d y * Ft := by
    rw [← gS_eq ch d y, sum_map_mul_right' Ft, ← sum_map_sub']
    apply sum_map_congr; intro i _; ring
  have hsplit : Qv cq y z - Fv * Ft =
      (cq.map (fun t => (((t.2 - ch.getD t.1.1 0 * ch.getD t.1.2 0 : ℚ)) : ℝ) * (cheb t.1.1 y * cheb t.1.2 z))).sum +
      ((List.range (d + 1)).map (fun i => (ch.getD i 0 : ℝ) * cheb i y * (gS ch (d - i) z - Ft))).sum +
      (gS ch d y - Fv) * Ft := by
    rw [a1, a2, hat_sum ch d cq hidx y z]; ring
  have hb : ((bnd ch Es G d cq : ℚ) : ℝ) = ((mism ch cq : ℚ) : ℝ) +
      ((((List.range (d + 1)).map (fun i => |ch.getD i 0| * Es.getD (d - i) 0)).sum : ℚ) : ℝ) +
      (Es.getD d 0 : ℝ) * (G : ℝ) := by
    rw [bnd, Rat.cast_add, Rat.cast_add, Rat.cast_mul]
  rw [hsplit, hb]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · unfold mism
    rw [cast_sum']
    apply abs_sum_le
    intro t _
    dsimp only
    rw [abs_mul, Rat.cast_abs]
    have h1 := cheb_abs_le y hy t.1.1
    have h2 := cheb_abs_le z hz t.1.2
    have hT : |cheb t.1.1 y * cheb t.1.2 z| ≤ 1 := by
      rw [abs_mul]; have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one; linarith
    exact mul_le_of_le_one_right (abs_nonneg _) hT
  · rw [cast_sum']
    apply abs_sum_le
    intro i _
    dsimp only
    rw [Rat.cast_mul, Rat.cast_abs, abs_mul, abs_mul]
    have hc := cheb_abs_le y hy i
    have he := ht (d - i) (Nat.sub_le d i)
    rw [abs_sub_comm] at he
    have h0 : 0 ≤ |(ch.getD i 0 : ℝ)| := abs_nonneg _
    calc |(ch.getD i 0 : ℝ)| * |cheb i y| * |gS ch (d - i) z - Ft| ≤ |(ch.getD i 0 : ℝ)| * 1 * (Es.getD (d - i) 0 : ℝ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hc h0) he (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hv hG (abs_nonneg _) ((abs_nonneg _).trans hv)

/-! ## Certificate for one scheme -/

structure RecipData where
  c : ℚ
  r : ℚ
  slo : ℚ
  shi : ℚ
  ch : List ℚ
  Es : List ℚ
  cells : List (List (ℚ × ℚ) × List (ℚ × ℚ))
  G : ℚ
  A : ℚ

def RecipData.oneAll (R : RecipData) (dmax : ℕ) : Bool :=
  (List.range (dmax + 1)).all (fun n => oneOK R.ch n R.c R.r (R.Es.getD n 0) R.slo R.shi
    (R.cells.getD n ([], [])).1 (R.cells.getD n ([], [])).2)

def RecipData.rowOK (R : RecipData) (d : ℕ) (row : List ((ℕ × ℕ) × ℚ) × ℚ) : Bool :=
  decide (row.1.map Prod.fst = hatIdx d) && decide (bnd R.ch R.Es R.G d row.1 * R.A ≤ row.2)

def RecipData.baseOK (R : RecipData) : Bool :=
  decide (0 ≤ R.G) && decide (1 ≤ R.G * R.slo) && decide (0 ≤ R.A) &&
    decide (-R.A ≤ 1 + (R.c - R.r) - 2 * (R.c + R.r)) && decide (1 + (R.c + R.r) - 2 * (R.c - R.r) ≤ R.A)

theorem Fr_bound (R : RecipData) (hb : R.baseOK = true) (h1 : R.oneAll 0 = true) (x : ℝ)
    (hx1 : (R.c : ℝ) - R.r ≤ x) (hx2 : x ≤ (R.c : ℝ) + R.r) : |Fr x| ≤ R.G := by
  simp only [RecipData.baseOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [RecipData.oneAll, List.all_eq_true, List.mem_range] at h1
  have h0 := h1 0 (by norm_num)
  simp only [oneOK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨hslo, hr⟩, hlo⟩, -⟩, -⟩, -⟩, -⟩ := h0
  have hslo' : (0 : ℝ) < R.slo := by exact_mod_cast hslo
  have hlo' : (R.slo : ℝ) * R.slo ≤ 2 - 2 * ((R.c : ℝ) + R.r) := by exact_mod_cast hlo
  have hG : (1 : ℝ) ≤ R.G * R.slo := by exact_mod_cast hb.1.1.1.2
  have hpos : 0 ≤ 2 - 2 * x := by nlinarith [mul_self_nonneg (R.slo : ℝ)]
  have hs1 : (R.slo : ℝ) ≤ Real.sqrt (2 - 2 * x) := by
    rw [← Real.sqrt_mul_self hslo'.le]; exact Real.sqrt_le_sqrt (by linarith)
  have hsp : 0 < Real.sqrt (2 - 2 * x) := lt_of_lt_of_le hslo' hs1
  have hG0 : (0 : ℝ) ≤ R.G := by exact_mod_cast hb.1.1.1.1
  unfold Fr
  rw [abs_of_pos (one_div_pos.mpr hsp), div_le_iff₀ hsp]
  nlinarith [mul_le_mul_of_nonneg_left hs1 hG0]

/-- **Convex turn, analytic half.** For `u, v, t ∈ [c - r, c + r]` and a checked row `(cq, e)` of degree `d`:
`D · F(v) F(t) ≤ D · Q(ŷ v, ŷ t) + e` with `D = 1 + u - v - t`. -/
theorem turn_recip (R : RecipData) (d : ℕ) (row : List ((ℕ × ℕ) × ℚ) × ℚ)
    (hb : R.baseOK = true) (h1 : R.oneAll d = true) (hrow : R.rowOK d row = true)
    (u v t : ℝ) (hu1 : (R.c : ℝ) - R.r ≤ u) (hu2 : u ≤ (R.c : ℝ) + R.r)
    (hv1 : (R.c : ℝ) - R.r ≤ v) (hv2 : v ≤ (R.c : ℝ) + R.r)
    (ht1 : (R.c : ℝ) - R.r ≤ t) (ht2 : t ≤ (R.c : ℝ) + R.r) :
    (1 + u - v - t) * (Fr v * Fr t) ≤
      (1 + u - v - t) * Qv row.1 ((v - R.c) / R.r) ((t - R.c) / R.r) + row.2 := by
  simp only [RecipData.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hidx, hbA⟩ := hrow
  have hb' := hb
  simp only [RecipData.baseOK, Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨⟨hG0, hG1⟩, hA0⟩, hAlo⟩, hAhi⟩ := hb'
  have h1' := h1
  simp only [RecipData.oneAll, List.all_eq_true, List.mem_range] at h1'
  have hr : (0 : ℝ) < R.r := by
    have h0 := h1' 0 (by omega)
    simp only [oneOK, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact_mod_cast h0.1.1.1.1.1.2
  have hnx : ∀ w : ℝ, (R.c : ℝ) - R.r ≤ w → w ≤ (R.c : ℝ) + R.r → |(w - R.c) / R.r| ≤ 1 := by
    intro w hw1 hw2
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]; constructor <;> linarith
  have hone : ∀ n ≤ d, ∀ w : ℝ, (R.c : ℝ) - R.r ≤ w → w ≤ (R.c : ℝ) + R.r →
      |Fr w - gS R.ch n ((w - R.c) / R.r)| ≤ R.Es.getD n 0 := by
    intro n hn w hw1 hw2
    exact one_dim R.ch n R.c R.r _ R.slo R.shi _ _ (h1' n (by omega)) w hw1 hw2
  have h10 : R.oneAll 0 = true := by
    simp only [RecipData.oneAll, List.all_eq_true, List.mem_range]
    intro n hn; exact h1' n (by omega)
  have hQ := two_dim R.ch R.Es R.G d row.1 hidx _ _ (Fr v) (Fr t) (hnx v hv1 hv2) (hnx t ht1 ht2)
    (hone d le_rfl v hv1 hv2) (fun n hn => hone n hn t ht1 ht2) (Fr_bound R hb h10 t ht1 ht2)
  have hD : |1 + u - v - t| ≤ R.A := by
    have a1 : (-R.A : ℝ) ≤ 1 + ((R.c : ℝ) - R.r) - 2 * ((R.c : ℝ) + R.r) := by exact_mod_cast hAlo
    have a2 : 1 + ((R.c : ℝ) + R.r) - 2 * ((R.c : ℝ) - R.r) ≤ R.A := by exact_mod_cast hAhi
    rw [abs_le]; constructor <;> linarith
  have hbA' : ((bnd R.ch R.Es R.G d row.1 : ℚ) : ℝ) * R.A ≤ row.2 := by exact_mod_cast hbA
  have hprod : |(1 + u - v - t) * (Qv row.1 ((v - R.c) / R.r) ((t - R.c) / R.r) - Fr v * Fr t)| ≤
      R.A * ((bnd R.ch R.Es R.G d row.1 : ℚ) : ℝ) := by
    rw [abs_mul]; exact mul_le_mul hD hQ (abs_nonneg _) (by exact_mod_cast hA0)
  have := neg_abs_le ((1 + u - v - t) * (Qv row.1 ((v - R.c) / R.r) ((t - R.c) / R.r) - Fr v * Fr t))
  nlinarith

end Thomson.Recip

/-! # The convex-turn rows of a degree-7 star (Claude, 2026-12-11; port of `BridgeTurn8`)

For a physical mesh and the star of a degree-7 vertex: at each link vertex `a = c k` with link
neighbours `b1 = c (k+1)`, `b2 = c (k+7)`,
* the two link faces at `a` have supporting normals (`support`), giving the face hypotheses of `turn_geom`;
* `b1`, `b2` lie weakly on opposite sides of the plane `0, P, a`: otherwise `same_side_cone` gives a unit
  direction in the open cones of both faces, against the uniqueness part of `physical`;
* `turn_geom` gives `Σ D / (|P - b| |a - b|) ≥ 0` and `turn_recip` (the checked reciprocal-product
  certificate) bounds each `turnV` row from below by the corresponding term.
Hence every convex-turn row of the certificate holds at the star. -/

namespace Thomson.StarBridge
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable SphereTriang Finset Thomson.StarInst Thomson.StarInst7
open Thomson.StarTurn Thomson.Recip Thomson.Sem

section turn
variable {p : Configuration 11} {fs : List Face}

set_option maxHeartbeats 4000000 in
theorem cone_of_finset (g : Face) (x y z : Fin 11) (hg : faceToFinset g = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (Y : Fin 3 → ℝ) (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hY : ∀ k, Y k = A * p x k + B * p y k + C * p z k) : cone p g Y true := by
  have mem : ∀ w, w ∈ faceToFinset g → w = g.1 ∨ w = g.2.1 ∨ w = g.2.2 := by
    intro w hw; simpa [faceToFinset] using hw
  have mx := mem x (by rw [hg]; simp)
  have my := mem y (by rw [hg]; simp)
  have mz := mem z (by rw [hg]; simp)
  show ∃ a b c : ℝ, (0 < a ∧ 0 < b ∧ 0 < c) ∧ ∀ k, Y k = a * p g.1 k + b * p g.2.1 k + c * p g.2.2 k
  obtain ⟨g1, g2, g3⟩ := g
  simp only at mx my mz ⊢
  rcases mx with rfl | rfl | rfl <;> rcases my with rfl | rfl | rfl <;> rcases mz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | exact ⟨A, B, C, ⟨hA, hB, hC⟩, fun k => (hY k).trans (by ring1)⟩
    | exact ⟨A, C, B, ⟨hA, hC, hB⟩, fun k => (hY k).trans (by ring1)⟩
    | exact ⟨B, A, C, ⟨hB, hA, hC⟩, fun k => (hY k).trans (by ring1)⟩
    | exact ⟨B, C, A, ⟨hB, hC, hA⟩, fun k => (hY k).trans (by ring1)⟩
    | exact ⟨C, A, B, ⟨hC, hA, hB⟩, fun k => (hY k).trans (by ring1)⟩
    | exact ⟨C, B, A, ⟨hC, hB, hA⟩, fun k => (hY k).trans (by ring1)⟩

theorem unit_scale (Y : Fin 3 → ℝ) (hY : 0 < Thomson.dot Y Y) :
    Thomson.dot (fun k => Y k / Real.sqrt (Thomson.dot Y Y)) (fun k => Y k / Real.sqrt (Thomson.dot Y Y)) = 1 := by
  have e : Thomson.dot (fun k => Y k / Real.sqrt (Thomson.dot Y Y)) (fun k => Y k / Real.sqrt (Thomson.dot Y Y)) =
      Thomson.dot Y Y / (Real.sqrt (Thomson.dot Y Y) * Real.sqrt (Thomson.dot Y Y)) := by
    conv_rhs => rw [Thomson.dot, Finset.sum_div]
    unfold Thomson.dot
    apply Finset.sum_congr rfl; intro k _; ring
  rw [e, Real.mul_self_sqrt hY.le, div_self hY.ne']

theorem face_sup (hsup : ∀ g ∈ fs, support p g) {g : Face} (hg : g ∈ fs) {x y z : Fin 11}
    (hgk : faceToFinset g = {x, y, z}) : ∃ n : Fin 3 → ℝ,
      dot3 n (p y) = dot3 n (p x) ∧ dot3 n (p z) = dot3 n (p x) ∧ (∀ j, dot3 n (p j) ≤ dot3 n (p x)) ∧
        0 < dot3 n (p x) := by
  obtain ⟨n, -, hpos, h2, h3, hup⟩ := hsup g hg
  have hall : ∀ w ∈ faceToFinset g, Thomson.dot n (p w) = Thomson.dot n (p g.1) := by
    intro w hw
    simp only [faceToFinset, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rfl
    · exact h2
    · exact h3
  have ex := hall x (by rw [hgk]; simp)
  have ey := hall y (by rw [hgk]; simp)
  have ez := hall z (by rw [hgk]; simp)
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · show Thomson.dot n (p y) = Thomson.dot n (p x); rw [ey, ex]
  · show Thomson.dot n (p z) = Thomson.dot n (p x); rw [ez, ex]
  · intro j; show Thomson.dot n (p j) ≤ Thomson.dot n (p x); rw [ex]; exact hup j
  · show 0 < Thomson.dot n (p x); rw [ex]; exact hpos

theorem fin7_ne1 : ∀ k : Fin 7, k + 1 ≠ k := by decide
theorem fin7_ne6 : ∀ k : Fin 7, k + 6 ≠ k := by decide
theorem fin7_ne17 : ∀ k : Fin 7, k + 1 ≠ k + 6 := by decide
theorem fin7_61 : ∀ k : Fin 7, k + 6 + 1 = k := by decide

set_option maxHeartbeats 4000000 in
/-- The two link neighbours of `c k` lie weakly on opposite sides of the plane `0, P, c k`. -/
theorem opp_of_star7 (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hcone : ∀ y : Fin 3 → ℝ, Thomson.dot y y = 1 → ∀ f ∈ fs, ∀ g ∈ fs, cone p f y true → cone p g y true → f = g)
    {v : Fin 11} {c : Fin 7 → Fin 11} {o : Fin 3 → Fin 11} (hst : IsStar7 fs v c o) (k : Fin 7)
    (hPa : dot3 (p v) (p (c k)) ^ 2 < 1) :
    det3 (p v) (p (c k)) (p (c (k + 1))) * det3 (p v) (p (c k)) (p (c (k + 6))) ≤ 0 := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨Y, ⟨A1, B1, C1, hA1, hB1, hC1, hY1⟩, ⟨A2, B2, C2, hA2, hB2, hC2, hY2⟩⟩ :=
    same_side_cone (p v) (p (c k)) (p (c (k + 1))) (p (c (k + 6))) (unit_of hs v) (unit_of hs _) hPa hneg
  obtain ⟨g1, hg1, hgk1⟩ := hst.face k
  obtain ⟨g2, hg2, hgk2⟩ := hst.face (k + 6)
  rw [fin7_61] at hgk2
  have dvk : v ≠ c k := fun h => hst.cv k h.symm
  have dv1 : v ≠ c (k + 1) := fun h => hst.cv _ h.symm
  have dv7 : v ≠ c (k + 6) := fun h => hst.cv _ h.symm
  have dk1 : c k ≠ c (k + 1) := fun h => fin7_ne1 k (hst.cinj h).symm
  have d7k : c (k + 6) ≠ c k := fun h => fin7_ne6 k (hst.cinj h)
  have d17 : c (k + 1) ≠ c (k + 6) := fun h => fin7_ne17 k (hst.cinj h)
  obtain ⟨n, hna, hnb, -, hnp⟩ := face_sup hsup hg1 hgk1
  have hnY : 0 < Thomson.dot n Y := by
    have e : Thomson.dot n Y = (A1 + B1 + C1) * Thomson.dot n (p v) := by
      have hna' : Thomson.dot n (p (c k)) = Thomson.dot n (p v) := hna
      have hnb' : Thomson.dot n (p (c (k + 1))) = Thomson.dot n (p v) := hnb
      simp only [Thomson.dot, Fin.sum_univ_three] at hna' hnb' ⊢
      rw [hY1 0, hY1 1, hY1 2]
      linear_combination B1 * hna' + C1 * hnb'
    rw [e]; exact mul_pos (by linarith) hnp
  have hYY : 0 < Thomson.dot Y Y := by
    by_contra h0
    push_neg at h0
    simp only [Thomson.dot, Fin.sum_univ_three] at h0 hnY
    have q0 : Y 0 * Y 0 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg (Y 1), mul_self_nonneg (Y 2)]) (mul_self_nonneg _)
    have q1 : Y 1 * Y 1 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg (Y 0), mul_self_nonneg (Y 2)]) (mul_self_nonneg _)
    have q2 : Y 2 * Y 2 = 0 :=
      le_antisymm (by nlinarith [mul_self_nonneg (Y 0), mul_self_nonneg (Y 1)]) (mul_self_nonneg _)
    rw [mul_self_eq_zero.mp q0, mul_self_eq_zero.mp q1, mul_self_eq_zero.mp q2] at hnY
    simp at hnY
  have hs0 : 0 < Real.sqrt (Thomson.dot Y Y) := Real.sqrt_pos.mpr hYY
  have c1 : cone p g1 (fun j => Y j / Real.sqrt (Thomson.dot Y Y)) true :=
    cone_of_finset g1 v (c k) (c (k + 1)) hgk1 dvk dv1 dk1 _ (A1 / Real.sqrt (Thomson.dot Y Y))
      (B1 / Real.sqrt (Thomson.dot Y Y)) (C1 / Real.sqrt (Thomson.dot Y Y))
      (div_pos hA1 hs0) (div_pos hB1 hs0) (div_pos hC1 hs0) (fun j => by simp only [hY1 j]; ring)
  have c2 : cone p g2 (fun j => Y j / Real.sqrt (Thomson.dot Y Y)) true :=
    cone_of_finset g2 v (c (k + 6)) (c k) hgk2 dv7 dvk d7k _ (A2 / Real.sqrt (Thomson.dot Y Y))
      (C2 / Real.sqrt (Thomson.dot Y Y)) (B2 / Real.sqrt (Thomson.dot Y Y))
      (div_pos hA2 hs0) (div_pos hC2 hs0) (div_pos hB2 hs0) (fun j => by simp only [hY2 j]; ring)
  have heq := hcone _ (unit_scale Y hYY) g1 hg1 g2 hg2 c1 c2
  subst heq
  rw [hgk1] at hgk2
  have hm : c (k + 1) ∈ ({v, c (k + 6), c k} : Finset (Fin 11)) := by rw [← hgk2]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact dv1 h.symm
  · exact d17 h
  · exact dk1 h.symm

/-- One `turnV` term dominates its geometric counterpart. -/
theorem turnV_ge7 (sc : Thomson.Star.Scheme) (s : Star7) (R : RecipData) (d : ℕ) (row : List ((ℕ × ℕ) × ℚ) × ℚ)
    (hb : R.baseOK = true) (h1 : R.oneAll d = true) (hrow : R.rowOK d row = true)
    (hc0 : (sc.cst 0).1 = R.c) (hr0 : (sc.cst 0).2.1 = R.r) (hc2 : (sc.cst 2).1 = R.c) (hr2 : (sc.cst 2).2.1 = R.r)
    (a b : V3) (hu : inR sc 0 (dot3 s.P a)) (hv : inR sc 0 (dot3 s.P b)) (ht : inR sc 2 (dot3 a b)) :
    Dt s.P a b / (chd s.P b * chd a b) ≤ turnV sc s row a b := by
  unfold inR at hu hv ht
  rw [hc0, hr0] at hu hv
  rw [hc2, hr2] at ht
  have key := turn_recip R d row hb h1 hrow _ _ _ hu.1 hu.2 hv.1 hv.2 ht.1 ht.2
  have e2 : Dt s.P a b / (chd s.P b * chd a b) =
      (1 + dot3 s.P a - dot3 s.P b - dot3 a b) * (Fr (dot3 s.P b) * Fr (dot3 a b)) := by
    unfold Fr Dt chd
    rw [one_div_mul_one_div, mul_one_div]
  rw [e2]
  unfold turnV nx
  rw [hc0, hr0, hc2, hr2]
  exact key

theorem oneAll_mono (R : RecipData) {d e : ℕ} (h : R.oneAll d = true) (hed : e ≤ d) : R.oneAll e = true := by
  simp only [RecipData.oneAll, List.all_eq_true, List.mem_range] at h ⊢
  intro n hn; exact h n (by omega)

set_option maxHeartbeats 4000000 in
/-- **The convex-turn rows hold at the star of a degree-7 vertex.** -/
theorem turn_of_star7 (hs : OnUnitSphere p) (hsup : ∀ g ∈ fs, support p g)
    (hσ : ∀ (n : Fin 3 → ℝ) (s : ℝ), Thomson.dot n n = 1 → (∀ k, Thomson.dot n (p k) ≤ s) → 6222 / 10000 ≤ s)
    (hcone : ∀ y : Fin 3 → ℝ, Thomson.dot y y = 1 → ∀ f ∈ fs, ∀ g ∈ fs, cone p f y true → cone p g y true → f = g)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot3 (p j) (p k) ≤ 283449 / 500000)
    {v : Fin 11} {c : Fin 7 → Fin 11} {o : Fin 3 → Fin 11}
    (hnn : ∀ j, dot3 (p v) (p (o j)) ≤ 2 * (283449 / 500000) - 1)
    (hst : IsStar7 fs v c o) (sc : Thomson.Star.Scheme)
    (hlo : ∀ g < 7, (sc.cst g).1 - (sc.cst g).2.1 ≤ (if g = 0 ∨ g = 2 then -2258 / 10000 else -1))
    (hhi : ∀ g < 7, (if g = 1 then 2 * (283449 / 500000) - 1 else 283449 / 500000) ≤ (sc.cst g).1 + (sc.cst g).2.1)
    (R : RecipData) (cvxD : List (List ((ℕ × ℕ) × ℚ) × ℚ))
    (hb : R.baseOK = true) (hone : R.oneAll cvxD.length = true)
    (hrows : ∀ i < cvxD.length, R.rowOK (i + 1) (cvxD.getD i ([], 0)) = true)
    (hc0 : (sc.cst 0).1 = R.c) (hr0 : (sc.cst 0).2.1 = R.r) (hc2 : (sc.cst 2).1 = R.c) (hr2 : (sc.cst 2).2.1 = R.r)
    (hM : R.c + R.r < 1) (hL : -1 < R.c - R.r) :
    ∀ i < cvxD.length, ∀ m ∈ List.range 7,
      0 ≤ turnV sc (starOf7 p v c o) (cvxD.getD i ([], 0)) ((starOf7 p v c o).cy m) ((starOf7 p v c o).cy (m + 1)) +
        turnV sc (starOf7 p v c o) (cvxD.getD i ([], 0)) ((starOf7 p v c o).cy m) ((starOf7 p v c o).cy (m + 7 - 1)) := by
  intro i hi m hm
  have F := samp_facts7 hs hsup hσ hcap hnn hst sc hlo hhi 2 (by norm_num)
  have mem1 : ((starOf7 p v c o).cy m, (starOf7 p v c o).cy (m + 1)) ∈ (starOf7 p v c o).samp 2 := by
    show _ ∈ (starOf7 p v c o).sS 1
    simp only [Star7.sS, List.mem_flatMap, List.mem_range]
    exact ⟨m, List.mem_range.mp hm, by simp⟩
  have mem2 : ((starOf7 p v c o).cy m, (starOf7 p v c o).cy (m + 7 - 1)) ∈ (starOf7 p v c o).samp 2 := by
    show _ ∈ (starOf7 p v c o).sS 1
    simp only [Star7.sS, List.mem_flatMap, List.mem_range]
    exact ⟨m, List.mem_range.mp hm, by simp⟩
  obtain ⟨l1, r1, hp1⟩ := F _ mem1
  obtain ⟨pa1, pb1⟩ := hp1 le_rfl
  obtain ⟨l2, r2, hp2⟩ := F _ mem2
  obtain ⟨pa2, pb2⟩ := hp2 le_rfl
  have ecy0 : (starOf7 p v c o).cy m = p (c (m7 m)) := rfl
  have ecy1 : (starOf7 p v c o).cy (m + 1) = p (c (m7 m + 1)) := by
    show p (c (m7 (m + 1))) = _; rw [m7_add]; rfl
  have ecy7 : (starOf7 p v c o).cy (m + 7 - 1) = p (c (m7 m + 6)) := by
    show p (c (m7 (m + 7 - 1))) = _; rw [show m + 7 - 1 = m + 6 by omega, m7_add]; rfl
  have eP : (starOf7 p v c o).P = p v := rfl
  have hpa : paL.getD 2 0 = 0 := rfl
  have hpb : pbL.getD 2 0 = 0 := rfl
  rw [hpa] at pa1 pa2
  rw [hpb] at pb1 pb2
  have t1 := turnV_ge7 sc (starOf7 p v c o) R (i + 1) _ hb (oneAll_mono R hone (by omega)) (hrows i hi)
    hc0 hr0 hc2 hr2 _ _ pa1 pb1 r1
  have t2 := turnV_ge7 sc (starOf7 p v c o) R (i + 1) _ hb (oneAll_mono R hone (by omega)) (hrows i hi)
    hc0 hr0 hc2 hr2 _ _ pa2 pb2 r2
  simp only [ecy0, ecy1, ecy7, eP] at l1 l2 r1 r2 pa1 pa2 pb1 pb2 t1 t2 ⊢
  -- geometry at `a = c (m7 m)`
  have hM' : (R.c : ℝ) + R.r < 1 := by exact_mod_cast hM
  have hL' : -1 < (R.c : ℝ) - R.r := by exact_mod_cast hL
  have rng : ∀ g, (g = 0 ∨ g = 2) → ∀ t : ℝ, inR sc g t → -1 < t ∧ t < 1 := by
    intro g hg t ht
    unfold inR at ht
    rcases hg with rfl | rfl
    · rw [hc0, hr0] at ht; constructor <;> linarith [ht.1, ht.2]
    · rw [hc2, hr2] at ht; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hu0, hu⟩ := rng 0 (Or.inl rfl) _ pa1
  obtain ⟨_, hv1⟩ := rng 0 (Or.inl rfl) _ pb1
  obtain ⟨_, hv2⟩ := rng 0 (Or.inl rfl) _ pb2
  have hPa : dot3 (p v) (p (c (m7 m))) ^ 2 < 1 := by nlinarith
  obtain ⟨g1, hg1, hgk1⟩ := hst.face (m7 m)
  obtain ⟨g2, hg2, hgk2⟩ := hst.face (m7 m + 6)
  rw [fin7_61] at hgk2
  obtain ⟨n1, f1a, f1b, f1up, h1p⟩ := face_sup hsup hg1 hgk1
  obtain ⟨n2, f2b, f2a, f2up, h2p⟩ := face_sup hsup hg2 hgk2
  have hopp := opp_of_star7 hs hsup hcone hst (m7 m) hPa
  have tg := turn_geom (p v) (p (c (m7 m))) (p (c (m7 m + 1))) (p (c (m7 m + 6))) n1 n2 (unit_of hs v)
    (unit_of hs _) (unit_of hs _) (unit_of hs _) hu hv1 hv2 l1 l2 f1a f1b (f1up _) h1p f2a f2b (f2up _) h2p hopp
  linarith

end turn

end Thomson.StarBridge

