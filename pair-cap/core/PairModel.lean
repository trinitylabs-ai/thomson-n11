import CapCeil.CapHigh

/-! Physical moment support and congruences for max-dot certificates.
No rank, regularity, genericity or unique marked-pair hypothesis.
Slots agree with cap_model.py: z = chord − 1, marked z = (chord − center)/half.
The denominator of the remaining measure stays 55, not 54. -/

namespace Thomson.PairModel
open Finset Thomson.Sem Thomson.DualCert
noncomputable section
abbrev Edge := Fin 11 × Fin 11
def edges : Finset Edge := univ.filter fun e => e.1 < e.2
theorem edge_mem {e : Edge} : e ∈ edges ↔ e.1 < e.2 := by simp [edges]
theorem edge_count : edges.card = 55 := by decide +kernel

def dt (p : Configuration 11) (e : Edge) := dot (p e.1) (p e.2)
def d (p : Configuration 11) (e : Edge) := Real.sqrt (sqDistance (p e.1) (p e.2))

theorem energy_edges (p : Configuration 11) :
    energy p = ∑ e ∈ edges, 1 / d p e := by
  unfold edges
  rw [sum_filter, Fintype.sum_prod_type]
  rfl

theorem exists_mark {p : Configuration 11} {m : ℝ} (h : CapChain.IsMaxDot p m) :
    ∃ e ∈ edges, dt p e = m := by
  obtain ⟨i, j, hij, hm⟩ := h.1
  exact ⟨(i, j), edge_mem.mpr hij, hm⟩

theorem d_sq {p : Configuration 11} (hp : OnUnitSphere p) (e : Edge) :
    d p e ^ 2 = 2 - 2 * dt p e := by
  unfold d dt
  rw [Real.sq_sqrt (sqDistance_nonneg _ _), sqDistance_eq_two_sub_dot (hp _) (hp _)]

theorem d_pos {p : Configuration 11} (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) :
    0 < d p e := Real.sqrt_pos.mpr (sqDistance_pos (hc _ _ (ne_of_lt (edge_mem.mp he))))

theorem d_le {p : Configuration 11} (hs : OnUnitSphere p) (e : Edge) :
    d p e ≤ 2 := by
  have h : -1 ≤ dt p e := (dot_bounds (hs _) (hs _)).1
  nlinarith [d_sq hs e]

/-- Arbitrary-degree reciprocal moments under any energy cap.
Use L=55 for D12+T24 and L=U+1/1000 for a stationary edge. -/
def nu (p : Configuration 11) (k : ℕ) : ℝ :=
  (∑ e ∈ edges, cheb k (d p e - 1) / d p e) / 55

theorem nu_abs {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    {L : ℝ} (hE : energy p ≤ L) (k : ℕ) : |nu p k| ≤ L / 55 := by
  unfold nu
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 55)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ hE
  rw [energy_edges]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro e he
  have hd := d_pos hc he
  rw [abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right
    (cheb_abs_le _ (abs_le.mpr ⟨by linarith, by linarith [d_le hs e]⟩) k) hd.le

theorem nu_obj (p : Configuration 11) : 55 * nu p 0 = energy p := by
  rw [nu, energy_edges]
  change 55 * ((∑ e ∈ edges, 1 / d p e) / 55) = _
  ring

theorem nu_one {p : Configuration 11} (hc : NoCollisions p) : nu p 1 = 1 - nu p 0 := by
  have h : (∑ e ∈ edges, cheb 1 (d p e - 1) / d p e) =
      ∑ e ∈ edges, (1 - cheb 0 (d p e - 1) / d p e) := by
    apply sum_congr rfl
    intro e he
    change (d p e - 1) / d p e = 1 - 1 / d p e
    rw [sub_div, div_self (d_pos hc he).ne']
  unfold nu
  rw [h, sum_sub_distrib, sum_const, edge_count, nsmul_eq_mul]
  norm_num
  <;> ring

/-- Outer interval for the chord of the marked edge, in rational form. -/
structure Window where
  a : ℚ
  b : ℚ
  lo : ℚ
  hi : ℚ

def Window.ok (w : Window) : Prop :=
  0 < w.lo ∧ w.lo < w.hi ∧ w.lo ^ 2 ≤ 2 - 2 * w.b ∧ 2 - 2 * w.a ≤ w.hi ^ 2
instance (w : Window) : Decidable w.ok := by unfold Window.ok; infer_instance

def Window.center (w : Window) : ℝ := ((w.lo : ℝ) + w.hi) / 2
def Window.half (w : Window) : ℝ := ((w.hi : ℝ) - w.lo) / 2
def Window.z (w : Window) (r : ℝ) : ℝ := (r - w.center) / w.half
def Window.q (w : Window) (r : ℝ) (k : ℕ) : ℝ := cheb k (w.z r) / r

variable {w : Window} {p : Configuration 11} {m : ℝ}
theorem lo_positive (hw : w.ok) : 0 < (w.lo : ℝ) := by exact_mod_cast hw.1

theorem lo_lt (hw : w.ok) : (w.lo : ℝ) < w.hi := by exact_mod_cast hw.2.1

theorem chord_floor (hw : w.ok) (hs : OnUnitSphere p)
    (hm : CapChain.IsMaxDot p m) (hb : m ≤ w.b) {e : Edge} (he : e ∈ edges) :
    (w.lo : ℝ) ≤ d p e := by
  have h : dt p e ≤ m := hm.2 _ _ (edge_mem.mp he)
  have hq : (w.lo : ℝ) ^ 2 ≤ 2 - 2 * (w.b : ℝ) := by exact_mod_cast hw.2.2.1
  have hn : 0 ≤ d p e := Real.sqrt_nonneg _
  nlinarith [d_sq hs e]

theorem chord_ceil (hw : w.ok) (hs : OnUnitSphere p)
    (ha : (w.a : ℝ) ≤ m) {e : Edge} (hmark : dt p e = m) :
    d p e ≤ w.hi := by
  have hq : 2 - 2 * (w.a : ℝ) ≤ (w.hi : ℝ) ^ 2 := by exact_mod_cast hw.2.2.2
  nlinarith [d_sq hs e, lo_positive hw, lo_lt hw]

theorem z_bounds (hw : w.ok) {r : ℝ} (hl : (w.lo : ℝ) ≤ r) (hh : r ≤ w.hi) :
    |w.z r| ≤ 1 := by
  have h := lo_lt hw
  have hp : 0 < w.half := by unfold Window.half; linarith
  rw [Window.z, abs_div, abs_of_pos hp, div_le_one hp, abs_le]
  unfold Window.center Window.half
  constructor <;> linarith

theorem marked_abs (hw : w.ok) {r : ℝ} (hl : (w.lo : ℝ) ≤ r) (hh : r ≤ w.hi) (k : ℕ) :
    |w.lo * w.q r k| ≤ 1 := by
  have hr := lt_of_lt_of_le (lo_positive hw) hl
  rw [Window.q, ← mul_div_assoc, abs_div, abs_mul, abs_of_pos (lo_positive hw),
    abs_of_pos hr, div_le_one hr]
  exact le_trans (mul_le_of_le_one_right (lo_positive hw).le
    (cheb_abs_le _ (z_bounds hw hl hh) k)) hl

theorem marked_pivot (hw : w.ok) {r : ℝ} (hl : (w.lo : ℝ) ≤ r) :
    w.q r 0 = 1 / w.center - w.half / w.center * w.q r 1 := by
  have hr := lt_of_lt_of_le (lo_positive hw) hl
  have h := lo_lt hw
  have hp : 0 < w.half := by unfold Window.half; linarith
  have hq : 0 < w.center := by unfold Window.center; linarith [lo_positive hw]
  change 1 / r = 1 / w.center - w.half / w.center * ((r - w.center) / w.half / r)
  field_simp
  <;> ring

theorem cap_quadratic (hs : OnUnitSphere p) (e : Edge) (b : ℝ) :
    b - 1/4 + cheb 1 (d p e - 1) + cheb 2 (d p e - 1) / 4 = b - dt p e := by
  let z := d p e - 1
  change b - 1/4 + z + (2*z*z-1)/4 = b - dt p e
  unfold z
  linarith [d_sq hs e]

/-- Sums retain the original weights, including after removal of the marked edge. -/
def mat {α : Type} (s : Finset α) (f : α → ℝ) (v : ℕ → α → ℝ) (i j : ℕ) :=
  ∑ e ∈ s, f e * v i e * v j e

theorem mat_psd {α : Type} (s : Finset α) (f : α → ℝ) (v : ℕ → α → ℝ)
    (n : ℕ) (hp : ∀ e ∈ s, 0 ≤ f e) : PSDn (mat s f v) n := by
  apply psd_avg s.toList f v n
  · simpa using hp
  · intro i _ j _
    rw [Finset.sum_map_toList]
    rfl

/-- Global cap rows and remaining cap rows, including all dimensions 25,24. -/
theorem cap_psd (hw : w.ok) (hs : OnUnitSphere p)
    (hm : CapChain.IsMaxDot p m) (hb : m ≤ w.b)
    (s : Finset Edge) (hsub : s ⊆ edges) (n : ℕ) :
    let v : ℕ → Edge → ℝ := fun i e => cheb i (d p e - 1)
    (PSDn (mat s (fun e => (d p e - w.lo) / (55 * d p e)) v) n) ∧
    (PSDn (mat s (fun e => (w.b - dt p e) / (55 * d p e)) v) n) := by
  dsimp only
  constructor
  · apply mat_psd
    intro e he
    have h := chord_floor hw hs hm hb (hsub he)
    have hp := lt_of_lt_of_le (lo_positive hw) h
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  · apply mat_psd
    intro e he
    have ht : dt p e ≤ m := hm.2 _ _ (edge_mem.mp (hsub he))
    have hn : 0 ≤ d p e := Real.sqrt_nonneg _
    exact div_nonneg (sub_nonneg.mpr (ht.trans hb)) (by positivity)

theorem remaining_chord (hs : OnUnitSphere p) (hc : NoCollisions p)
    (e0 : Edge) (n : ℕ) :
    let v : ℕ → Edge → ℝ := fun i e => cheb i (d p e - 1)
    (PSDn (mat (edges.erase e0) (fun e => (1 + (d p e - 1)) / (55 * d p e)) v) n) ∧
    (PSDn (mat (edges.erase e0) (fun e => (1 - (d p e - 1)) / (55 * d p e)) v) n) := by
  dsimp only
  constructor <;> apply mat_psd <;> intro e he <;>
    have hp := d_pos hc (mem_of_mem_erase he)
  · exact div_nonneg (by linarith) (by positivity)
  · exact div_nonneg (by linarith [d_le hs e]) (by positivity)

theorem marked_chord (hw : w.ok) {r : ℝ} (hl : (w.lo : ℝ) ≤ r) (hh : r ≤ w.hi) (n : ℕ) :
    let v : ℕ → Unit → ℝ := fun i _ => cheb i (w.z r)
    (PSDn (mat univ (fun _ => (1 + w.z r) / r) v) n) ∧
    (PSDn (mat univ (fun _ => (1 - w.z r) / r) v) n) := by
  have hr := lt_of_lt_of_le (lo_positive hw) hl
  obtain ⟨hz0,hz1⟩ := abs_le.mp (z_bounds hw hl hh)
  dsimp only
  constructor <;> apply mat_psd <;> intro _ _ <;> exact div_nonneg (by linarith) hr.le

theorem remaining_identity (p : Configuration 11) {e : Edge} (he : e ∈ edges) (k : ℕ) :
    (∑ a ∈ edges.erase e, cheb k (d p a - 1) / d p a) / 55 =
      nu p k - (cheb k (d p e - 1) / d p e) / 55 := by
  unfold nu
  rw [← sum_erase_add _ _ he]; ring

#print axioms nu_obj
#print axioms nu_abs
#print axioms marked_abs
#print axioms marked_pivot
#print axioms cap_psd
#print axioms remaining_chord
#print axioms marked_chord
#print axioms remaining_identity
end
end Thomson.PairModel
