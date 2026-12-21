import Schur725
import Columns725

/- One common Schur energy row for all the harmonic sectors, including
   the singular case d = 0. No inversion of d is permitted. -/
namespace ExactSoc
open Thomson.Label725 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async true
noncomputable section

theorem diag {K : Kernel} (h : Columns K) (i : ℕ) : 0 ≤ K i i := by
  induction h with
  | vec x => exact mul_self_nonneg _
  | plus _ _ x y => exact add_nonneg x y
  | times c _ a => exact mul_nonneg c a

theorem pair_quad {K : Kernel} (h : Columns K) (i j : ℕ) (a b : ℝ) :
    0 ≤ a^2 * K i i + 2*a*b*K i j + b^2 * K j j := by
  induction h with
  | vec x => linarith only [sq_nonneg (a*x i+b*x j)]
  | plus _ _ u v => linarith only [u,v]
  | times c _ u => linarith only [mul_nonneg c u]

theorem pair_cs {K : Kernel} (h : Columns K) (i j : ℕ) :
    (K i j)^2 ≤ K i i * K j j := by
  rcases (diag h i).eq_or_lt with h0|h0
  · rcases (diag h j).eq_or_lt with h1|h1
    · have a := pair_quad h i j 1 (-K i j)
      rw [← h0,← h1] at a ⊢
      linarith only [a]
    · apply le_of_mul_le_mul_right _ h1
      linarith only [pair_quad h i j (K j j) (-K i j)]
  · apply le_of_mul_le_mul_right _ h0
    linarith only [pair_quad h i j (-K i j) (K i i)]

def schurTrace (t : Tail) (K : Kernel) : ℝ :=
  ∑ i ∈ range t.n, K (i+1) (i+1)
def aux (r : Record) (t : Tail) (K : Kernel) : ℝ :=
  ((t.q : ℝ)*K 0 0 + 2*(∑ i ∈ range t.n, (val t i : ℝ)*K 0 (i+1))) / (r.d:ℝ)
def weight (r : Record) : ℝ := (r.p : ℝ) / (r.d:ℝ)

theorem one_arm {r : Record} (hr : r ∈ rows) {t : Tail} (ht : t ∈ r.ch)
    {K : Kernel} (hk : Columns K) :
    0 ≤ weight r * schurTrace t K + aux r t K := by
  have hh : ∑ i ∈ range t.n, K 0 (i+1) ^ 2 ≤ schurTrace t K * K 0 0 := by
    rw [schurTrace,Finset.sum_mul]
    exact sum_le_sum fun i _ => (pair_cs hk 0 (i+1)).trans_eq (mul_comm _ _)
  have u : 0 ≤ schurTrace t K := sum_nonneg fun i _ => diag hk (i+1)
  have a := sound hr ht u (diag hk 0) (fun i => K 0 (i+1)) hh
  unfold weight aux
  unfold price at a
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a]

/-- The exponent e keys the singleton and all columns from the same sector.
    No bound is needed on the 17 free traces, even at a zero singleton. -/
abbrev Witness := Tail → Kernel
def lower (r : Record) (E c : ℝ) (K : Witness) :=
  weight r * (E-c) + (r.ch.map fun t => aux r t (K t)).sum
theorem combined {r : Record} (hr : r ∈ rows) {K : Witness}
    (hk : ∀ t ∈ r.ch, Columns (K t)) {E c : ℝ}
    (total : c + (r.ch.map fun t => schurTrace t (K t)).sum ≤ E) :
    0 ≤ lower r E c K := by
  have e : ∀ L : List Tail, (∀ t ∈ L, t ∈ r.ch) →
      0 ≤ weight r * (L.map fun t => schurTrace t (K t)).sum +
        (L.map fun t => aux r t (K t)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      intro h
      have ht := h t List.mem_cons_self
      have a := one_arm hr ht (hk t ht)
      have b := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith only [a,b]
  have w : 0 ≤ weight r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have a := mul_le_mul_of_nonneg_left total w
  unfold lower
  linarith only [a,e r.ch (fun _ h => h)]
end
end ExactSoc
#print axioms ExactSoc.pair_cs
#print axioms ExactSoc.one_arm
#print axioms ExactSoc.combined
