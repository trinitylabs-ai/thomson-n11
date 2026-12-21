import Proof725

/- The coefficient expression of each SOC only uses K₀₀ and K₀ᵢ.
   Trace is charged only on the input side of Cold.known.
   Match these entries without reconstructing dense feature columns. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open ExactSoc Thomson.Label725 Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

structure OK (t : Tail) (K : Kernel) : Prop where
  pivot : 0 ≤ K 0 0
  quad : ∀ i < t.n, ∀ a b : ℝ, 0 ≤ a^2 * K 0 0 +
    2*a*b*K 0 (i+1) + b^2 * K (i+1) (i+1)

/-- This uses just the size-two instance of Jet.price_psd. The two directed
    entries are averaged, so separate symmetry proofs are unnecessary. -/
def sym {ι : Type} (A : ι → ι → ℝ) (f : ℕ → ι) : Kernel :=
  fun i j => (A (f i) (f j) + A (f j) (f i)) / 2

theorem two {ι : Type} (A : ι → ι → ℝ)
    (h : ∀ (g : ℕ → ι) (v : ℕ → ℝ),
      0 ≤ ∑ i ∈ range 2, ∑ j ∈ range 2, v i * A (g i) (g j) * v j)
    (t : Tail) (f : ℕ → ι) : OK t (sym A f) := by
  have H (i : ℕ) (a b : ℝ) : 0 ≤ a^2 * sym A f 0 0 +
      2*a*b*sym A f 0 (i+1) + b^2 * sym A f (i+1) (i+1) := by
    have u := h (fun j => if j = 0 then f 0 else f (i+1))
      (fun j => if j = 0 then a else b)
    simp [Finset.sum_range_succ] at u
    unfold sym
    linarith only [u]
  exact ⟨by simpa using H 0 1 0,fun i _ => H i⟩

/-- The zero convention is valid even when the singleton vector vanishes. -/
def thin (K : Kernel) : Kernel := fun i j => (1 / K 0 0) * (K 0 i * K 0 j)

variable {t : Tail} {K : Kernel}

theorem cols (h : OK t K) : Columns (thin K) :=
  (Columns.vec (K 0)).times (div_nonneg zero_le_one h.pivot)

theorem head (K : Kernel) : thin K 0 0 = K 0 0 := by
  by_cases hz : K 0 0 = 0
  · simp [thin,hz]
  unfold thin
  field_simp

theorem spoke (h : OK t K) (i : ℕ) (hi : i < t.n) :
    thin K 0 (i+1) = K 0 (i+1) := by
  by_cases hz : K 0 0 = 0
  · have u := h.quad i hi (-(K (i+1) (i+1)+1)/2) (K 0 (i+1))
    rw [hz] at u
    have hh : K 0 (i+1) = 0 := by
      by_contra hne
      linarith only [u,sq_pos_of_ne_zero hne]
    simp [thin,hh]
  unfold thin
  field_simp

theorem tail_le (h : OK t K) (i : ℕ) (hi : i < t.n) :
    thin K (i+1) (i+1) ≤ K (i+1) (i+1) := by
  rcases h.pivot.eq_or_lt with hz|hp
  · simpa [thin,← hz] using h.quad i hi 0 1
  have u := h.quad i hi (K 0 (i+1)) (-K 0 0)
  unfold thin
  rw [one_div, inv_mul_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [u]

theorem trace_le (h : OK t K) : schurTrace t (thin K) ≤ schurTrace t K :=
  sum_le_sum fun i hi => tail_le h i (mem_range.mp hi)

theorem price_eq (r : Record) (h : OK t K) :
    aux r t (thin K) = aux r t K := by
  unfold aux
  rw [head]
  have he : (∑ i ∈ range t.n, (val t i : ℝ)*thin K 0 (i+1)) =
      ∑ i ∈ range t.n, (val t i : ℝ)*K 0 (i+1) := by
    exact sum_congr rfl fun i hi => by rw [spoke h i (mem_range.mp hi)]
  rw [he]

def trim (F : ExactSoc.Witness) : ExactSoc.Witness := fun u => thin (F u)
variable {r : ExactSoc.Record} {F : ExactSoc.Witness}

theorem traces (h : ∀ u ∈ r.ch, OK u (F u)) :
    (r.ch.map fun u => schurTrace u (trim F u)).sum ≤
    (r.ch.map fun u => schurTrace u (F u)).sum := by
  generalize r.ch = xs at *
  induction xs with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (trace_le (h u List.mem_cons_self))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem cost (h : ∀ u ∈ r.ch, OK u (F u)) (E c : ℝ) :
    single r E c (trim F) = single r E c F := by
  have e : (r.ch.map fun u => aux r u (trim F u)) = r.ch.map fun u => aux r u (F u) :=
    List.map_congr_left fun u hu => price_eq r (h u hu)
  unfold single ExactSoc.lower
  rw [e]

def build {x : Config} {b q : ℝ} (h : ∀ u ∈ r.ch, OK u (F u))
    (ht : b + (r.ch.map fun u => schurTrace u (F u)).sum ≤ energy x - q) :
    Cold r x where
  K := trim F
  base := b
  polynomials := q
  cols := fun u hu => cols (h u hu)
  known := (add_le_add (le_refl b) (traces h)).trans ht

theorem build_price {x : Config} {b q : ℝ} (h : ∀ u ∈ r.ch, OK u (F u))
    (ht : b + (r.ch.map fun u => schurTrace u (F u)).sum ≤ energy x - q) (E c : ℝ) :
    single r E c (build h ht).K = single r E c F := cost h E c

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.two
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.build
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.build_price
