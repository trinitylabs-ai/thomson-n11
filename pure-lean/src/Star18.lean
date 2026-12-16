import GraphSeven

/-! Two trivalent stars meeting a common six-star.
All three graphs share the same eight angular inequalities. -/
namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Real

def StarBounds (a b c : ℕ) : Prop :=
  ∀ {p : Configuration 11} {fs : List Face}, physical p fs →
    ∀ {f : Face}, f ∈ fs → ∀ {i j k : Fin 11},
    (i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) → (j=f.1 ∨ j=f.2.1 ∨ j=f.2.2) →
    (k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) → i ≠ j → i ≠ k → j ≠ k →
    780 * dot (p j) (p k) + 1100 * dot (p i) (p k) +
      1000 * Real.arccos (cosGap p i j k) + 1200 * Real.arccos (cosGap p j i k) ≤ (a:ℝ) ∧
    1000 * Real.arccos (cosGap p i j k) - 1100 * dot (p i) (p k) -
      1100 * dot (p i) (p j) ≤ (b:ℝ) ∧
    1200 * Real.arccos (cosGap p i j k) - 780 * dot (p i) (p k) -
      780 * dot (p i) (p j) ≤ (c:ℝ)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

private abbrev shapeA (fs : List Face) : Prop :=
  (∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) ∧ fs.Nodup ∧
    fs.filter (fun f => hasVertex f 9) = [(4,6,9), (4,8,9), (5,7,9), (5,8,9), (6,9,10), (7,9,10)] ∧
    fs.filter (fun f => hasVertex f 8) = [(4,5,8), (4,8,9), (5,8,9)] ∧
    fs.filter (fun f => hasVertex f 10) = [(6,7,10), (6,9,10), (7,9,10)]

private theorem starA {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hs : shapeA fs) {a b c : ℕ} (bounds : StarBounds a b c)
    (price : 2 * (a:ℝ) + b + c < 3400 * Real.pi) : False := by
  obtain ⟨hc,nd,s0,s1,s2⟩ := hs
  have e0 := Turn18.angle_sum_list hp hc nd 9
  rw [s0] at e0
  have e1 := Turn18.angle_sum_list hp hc nd 8
  rw [s1] at e1
  have e2 := Turn18.angle_sum_list hp hc nd 10
  rw [s2] at e2
  change Real.arccos (cosGap p 9 4 6) + (Real.arccos (cosGap p 9 4 8) + (Real.arccos (cosGap p 9 5 7) + (Real.arccos (cosGap p 9 5 8) + (Real.arccos (cosGap p 9 10 6) + (Real.arccos (cosGap p 9 10 7) + (0)))))) = 2 * π at e0
  change Real.arccos (cosGap p 8 4 5) + (Real.arccos (cosGap p 8 9 4) + (Real.arccos (cosGap p 8 9 5) + (0))) = 2 * π at e1
  change Real.arccos (cosGap p 10 6 7) + (Real.arccos (cosGap p 10 6 9) + (Real.arccos (cosGap p 10 7 9) + (0))) = 2 * π at e2
  simp only [add_zero] at e0 e1 e2
  rw [cosGap_symm p 9 4 8, cosGap_symm p 9 5 8] at e0
  rw [cosGap_symm p 10 6 9, cosGap_symm p 10 7 9] at e2
  have h0 : (4,8,9) ∈ fs := by
    have h : (4,8,9) ∈ fs.filter (fun f => hasVertex f 9) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r0 := (bounds hp h0 (i := 9) (j := 8) (k := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h1 : (5,8,9) ∈ fs := by
    have h : (5,8,9) ∈ fs.filter (fun f => hasVertex f 9) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r1 := (bounds hp h1 (i := 9) (j := 8) (k := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h2 : (6,9,10) ∈ fs := by
    have h : (6,9,10) ∈ fs.filter (fun f => hasVertex f 9) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r2 := (bounds hp h2 (i := 9) (j := 10) (k := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h3 : (7,9,10) ∈ fs := by
    have h : (7,9,10) ∈ fs.filter (fun f => hasVertex f 9) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r3 := (bounds hp h3 (i := 9) (j := 10) (k := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h4 : (4,6,9) ∈ fs := by
    have h : (4,6,9) ∈ fs.filter (fun f => hasVertex f 9) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r4 := (bounds hp h4 (i := 9) (j := 4) (k := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.1
  have h5 : (5,7,9) ∈ fs := by
    have h : (5,7,9) ∈ fs.filter (fun f => hasVertex f 9) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r5 := (bounds hp h5 (i := 9) (j := 5) (k := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.1
  have h6 : (4,5,8) ∈ fs := by
    have h : (4,5,8) ∈ fs.filter (fun f => hasVertex f 8) := by rw [s1]; decide
    exact (List.mem_filter.mp h).1
  have r6 := (bounds hp h6 (i := 8) (j := 4) (k := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2
  have h7 : (6,7,10) ∈ fs := by
    have h : (6,7,10) ∈ fs.filter (fun f => hasVertex f 10) := by rw [s2]; decide
    exact (List.mem_filter.mp h).1
  have r7 := (bounds hp h7 (i := 10) (j := 6) (k := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2
  linarith only [e0,e1,e2,r0,r1,r2,r3,r4,r5,r6,r7,price]

private abbrev shapeB (fs : List Face) : Prop :=
  (∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) ∧ fs.Nodup ∧
    fs.filter (fun f => hasVertex f 1) = [(0,1,2), (0,1,3), (1,2,4), (1,3,5), (1,4,7), (1,5,7)] ∧
    fs.filter (fun f => hasVertex f 0) = [(0,1,2), (0,1,3), (0,2,3)] ∧
    fs.filter (fun f => hasVertex f 7) = [(1,4,7), (1,5,7), (4,5,7)]

private theorem starB {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hs : shapeB fs) {a b c : ℕ} (bounds : StarBounds a b c)
    (price : 2 * (a:ℝ) + b + c < 3400 * Real.pi) : False := by
  obtain ⟨hc,nd,s0,s1,s2⟩ := hs
  have e0 := Turn18.angle_sum_list hp hc nd 1
  rw [s0] at e0
  have e1 := Turn18.angle_sum_list hp hc nd 0
  rw [s1] at e1
  have e2 := Turn18.angle_sum_list hp hc nd 7
  rw [s2] at e2
  change Real.arccos (cosGap p 1 2 0) + (Real.arccos (cosGap p 1 3 0) + (Real.arccos (cosGap p 1 2 4) + (Real.arccos (cosGap p 1 3 5) + (Real.arccos (cosGap p 1 4 7) + (Real.arccos (cosGap p 1 5 7) + (0)))))) = 2 * π at e0
  change Real.arccos (cosGap p 0 1 2) + (Real.arccos (cosGap p 0 1 3) + (Real.arccos (cosGap p 0 2 3) + (0))) = 2 * π at e1
  change Real.arccos (cosGap p 7 1 4) + (Real.arccos (cosGap p 7 1 5) + (Real.arccos (cosGap p 7 4 5) + (0))) = 2 * π at e2
  simp only [add_zero] at e0 e1 e2
  rw [cosGap_symm p 1 2 0, cosGap_symm p 1 3 0, cosGap_symm p 1 4 7, cosGap_symm p 1 5 7] at e0
  have h0 : (0,1,2) ∈ fs := by
    have h : (0,1,2) ∈ fs.filter (fun f => hasVertex f 1) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r0 := (bounds hp h0 (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h1 : (0,1,3) ∈ fs := by
    have h : (0,1,3) ∈ fs.filter (fun f => hasVertex f 1) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r1 := (bounds hp h1 (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h2 : (1,4,7) ∈ fs := by
    have h : (1,4,7) ∈ fs.filter (fun f => hasVertex f 1) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r2 := (bounds hp h2 (i := 1) (j := 7) (k := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h3 : (1,5,7) ∈ fs := by
    have h : (1,5,7) ∈ fs.filter (fun f => hasVertex f 1) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r3 := (bounds hp h3 (i := 1) (j := 7) (k := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  have h4 : (1,2,4) ∈ fs := by
    have h : (1,2,4) ∈ fs.filter (fun f => hasVertex f 1) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r4 := (bounds hp h4 (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.1
  have h5 : (1,3,5) ∈ fs := by
    have h : (1,3,5) ∈ fs.filter (fun f => hasVertex f 1) := by rw [s0]; decide
    exact (List.mem_filter.mp h).1
  have r5 := (bounds hp h5 (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.1
  have h6 : (0,2,3) ∈ fs := by
    have h : (0,2,3) ∈ fs.filter (fun f => hasVertex f 0) := by rw [s1]; decide
    exact (List.mem_filter.mp h).1
  have r6 := (bounds hp h6 (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2
  have h7 : (4,5,7) ∈ fs := by
    have h : (4,5,7) ∈ fs.filter (fun f => hasVertex f 7) := by rw [s2]; decide
    exact (List.mem_filter.mp h).1
  have r7 := (bounds hp h7 (i := 7) (j := 4) (k := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2
  linarith only [e0,e1,e2,r0,r1,r2,r3,r4,r5,r6,r7,price]

theorem star (g : ℕ) (hg : g ∈ [271,962,966]) (p : Configuration 11)
    (h : Registered.Cell g p) {a b c : ℕ} (bounds : StarBounds a b c)
    (price : 2 * (a:ℝ) + b + c < 3400 * Real.pi) : False := by
  obtain ⟨t,rfl,σ,hp⟩ := h
  have eq : t = 271 ∨ t = 962 ∨ t = 966 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    simp only [Fin.ext_iff]
    exact hg
  rcases eq with rfl|rfl|rfl
  · exact starA hp (by decide +kernel) bounds price
  · exact starB hp (by decide +kernel) bounds price
  · exact starB hp (by decide +kernel) bounds price

theorem star_budget : 2 * ((3749 : ℕ) : ℝ) + ((1323 : ℕ) : ℝ) + ((1858 : ℕ) : ℝ) <
    3400 * Real.pi := by
  norm_num
  linarith only [Real.pi_gt_d4]

end Thomson.Graph18
#print axioms Thomson.Graph18.star
#print axioms Thomson.Graph18.star_budget
