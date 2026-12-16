import FuseSound

namespace Thomson.GridPoly.Fuse
open PairModel PairEdge Combined Finset
noncomputable section
set_option maxHeartbeats 1200000

/-- The same 55-pair price definition is used for every window.
The total includes one copy, not two, of the selected global arm. -/
def chordAmount (p : Config) (e : Edge) :=
    (amount selectedA selectedD (d p e) +
      ∑ a ∈ edges.erase e, amount ordinaryA ordinaryD (d p a)) / 55

theorem mean_unordered (p : Config) (f : ℝ → ℝ) :
    mean p f = (∑ a ∈ edges, f (dt p a)) / 55 := by
  have h := orient_edges (fun i j => f (dot (p i) (p j))) (fun i j => congrArg f (dot_comm _ _))
  have hd (i : PairEdge.Site) : other i = univ.filter (fun j => i ≠ j) := by
    ext j; simp [other,ne_comm]
  simp only [mean,hd,sum_filter]
  rw [h]
  unfold dt
  ring

theorem combine {p : Config} (s : OnUnitSphere p) (st : Stationary p)
    {m : ℝ} (hm : CapChain.IsMaxDot p m) (hl : 5667263/10000000 ≤ m) (hu : m ≤ 57/100)
    {e : Edge} (he : e ∈ edges) (heq : dt p e = m) :
    (rate m + 54 * (49/10000000)) / 55 ≤ chordAmount p e + combinedRows p := by
  have hd (a : Edge) : Real.sqrt (2-2*dt p a) = d p a := by
    rw [← d_sq s a]; exact Real.sqrt_sq (Real.sqrt_nonneg _)
  have ho (a : Edge) (ha : a ∈ edges.erase e) :
      (49:ℝ)/10000000 ≤ amount ordinaryA ordinaryD (d p a) +
        forceFn (dt p a) - floorFn (dt p a) := by
    have h0 : -1 ≤ dt p a := (dot_bounds (s _) (s _)).1
    have h1 : dt p a ≤ m := hm.2 _ _ (edge_mem.mp (mem_erase.mp ha).2)
    have h2 := ordinary_min h0 (h1.trans hu)
    rw [ordinaryPrice,prize,hd] at h2
    exact h2
  have h := marked_min hl hu
  rw [← heq,markedPrice,prize,hd] at h
  have hc : (edges.erase e).card = 54 := by rw [card_erase_of_mem he,edge_count]
  have re := add_le_add h (sum_le_sum ho)
  rw [sum_const, hc, nsmul_eq_mul, sum_sub_distrib, sum_add_distrib] at re
  push_cast at re
  have hsum : (rate m + 54 * (49/10000000)) / 55 ≤
      chordAmount p e + mean p forceFn - mean p floorFn := by
    rw [chordAmount,mean_unordered,mean_unordered,← add_sum_erase _ _ he,
      ← add_sum_erase _ (fun a => floorFn (dt p a)) he,← heq]
    linarith only [re]
  linarith only [hsum,bonus s,power s st]

end
end Thomson.GridPoly.Fuse
#print axioms Thomson.GridPoly.Fuse.combine
