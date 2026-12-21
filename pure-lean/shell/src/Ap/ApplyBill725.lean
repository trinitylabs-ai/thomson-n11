import Bridge725

namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Price725 G725Local Input725
set_option maxHeartbeats 5400000
set_option maxRecDepth 20000
set_option Elab.async true

def inRange (k : ℕ) := (source k).rows.all (fun i => decide (i < 402))
theorem rows76 : (List.range 76).all inRange = true := by decide +kernel

theorem validRows (k : ℕ) (hk : k < 76) : ∀ i ∈ (source k).rows, i < 402 := by
  intro i hi
  have h := List.all_eq_true.mp rows76 k (List.mem_range.mpr hk)
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem repriced (h : ∀ k < 76, OnDomain (source k)) : Priced source :=
  fun k hk => lift (h k hk) (validRows k hk)

/-- Evaluate the actual stored quadratic form on an arbitrarily long
 list of columns. A column is identified by its block code and index. -/
noncomputable def evalBlock (fmt : G725Local.Codec) (r : ℕ) (y : ℕ → ℝ) : ℝ :=
  match fmt with
  | .grid =>
    LocalPSD.quad (Pad.mat (Grid.zeros r) (Svec.phys (Grid.A r))) (fun i => y i.val) +
      ∑ i, Pad.vec (Grid.zeros r) (fun _ : Fin (Grid.n r) => (Grid.d r : ℝ) / Svec.Q) i * y i.val ^ 2
  | .full =>
    LocalPSD.quad (Pad.mat (FullGrid.zeros r) (Svec.phys (FullGrid.A r))) (fun i => y i.val) +
      ∑ i, Pad.vec (FullGrid.zeros r) (fun _ : Fin (FullGrid.n r) => (FullGrid.d r : ℝ) / Svec.Q) i * y i.val ^ 2
  | .window =>
    LocalPSD.quad (Pad.mat (Window.zeros r) (Svec.phys (Window.A r))) (fun i => y i.val) +
      ∑ i, Pad.vec (Window.zeros r) (fun _ : Fin (Window.n r) => (Window.d r : ℝ) / Svec.Q) i * y i.val ^ 2

theorem block_pos {fmt : G725Local.Codec} {r : ℕ} (h : G725Local.good fmt r) (y : ℕ → ℝ) :
    0 ≤ evalBlock fmt r y := by
  cases fmt with
  | grid => exact (show Grid.Good r from h) (fun i => y i.val)
  | full => exact (show FullGrid.Good r from h) (fun i => y i.val)
  | window => exact (show Window.Good r from h) (fun i => y i.val)

structure Column (e : G725Local.Entry) where
  idx : Fin e.codes.length
  coeff : ℝ
  pos : 0 ≤ coeff
  v : ℕ → ℝ
noncomputable def contribution {e : G725Local.Entry} (c : Column e) :=
  c.coeff * evalBlock e.fmt e.codes[c.idx] c.v

theorem sum_pos {e : G725Local.Entry} (h : ∀ z ∈ e.codes, G725Local.good e.fmt z)
    (cs : List (Column e)) : 0 ≤ (cs.map contribution).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg c.pos (block_pos (h _ (List.getElem_mem c.idx.isLt)) c.v)) ih

/-- Domain-dependent target. The inequality must be proved for the actual
configuration in the specified input packet, not for an unrelated box. -/
def Residue (d : Packet) : Prop :=
  ∀ x : Configuration 11, physical x Face725 → energy x ≤ comparisonU →
    Supports x d.domain → ∀ i ∈ d.rows,
    ∀ b, Bill.costs[i]? = some b → ∀ e ∈ G725Local.entries, e.idx = i →
     ∃ cs : List (Column e),
      (Bill.net b : ℝ) + (cs.map contribution).sum ≤
        b.den * ((Thomson.Price725.unit : ℝ) * signed (atEntry i) x)

theorem apply_residue {d : Packet} (h : Residue d) : OnDomain d := by
  intro x hx he hd i hi b hb e ht ho hh
  obtain ⟨cs, hs⟩ := h x hx he hd i hi b hb e ht ho
  exact le_trans (le_add_of_nonneg_right (sum_pos hh cs)) hs

theorem of_residues (h : ∀ k < 76, Residue (source k)) : Priced source :=
  repriced (fun k hk => apply_residue (h k hk))

theorem energy_if (h : ∀ k < 76, Residue (source k)) {p : Configuration 11}
    (hc : Registered.Cell 725 p) : comparisonU < energy p :=
  Input725.energy725_if (of_residues h) hc

end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.validRows
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.block_pos
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.sum_pos
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.repriced
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.of_residues
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.energy_if
