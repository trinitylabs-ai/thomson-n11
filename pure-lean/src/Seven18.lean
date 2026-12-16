import Turn18
import Face18
import census_bridge.RegisteredCell

/-! Shared two-star obstruction. The three universal face inequalities
are explicit hypotheses, independent of catalog labels and graph IDs. -/
namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Real

def SevenBounds : Prop :=
  ∀ {p : Configuration 11} {fs : List Face}, physical p fs →
    ∀ {f : Face}, f ∈ fs → ∀ {i j k : Fin 11},
    (i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) → (j=f.1 ∨ j=f.2.1 ∨ j=f.2.2) →
    (k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) → i ≠ j → i ≠ k → j ≠ k →
    829 * dot (p j) (p k) + 543 * dot (p i) (p k) +
      1000 * Real.arccos (cosGap p i j k) + 871 * Real.arccos (cosGap p j i k) ≤ 3220 ∧
    1000 * Real.arccos (cosGap p i j k) - 543 * dot (p i) (p k) -
      543 * dot (p i) (p j) ≤ 1800 ∧
    871 * Real.arccos (cosGap p i j k) - 829 * dot (p i) (p j) ≤ 1720


/-- Only finite label data are in this test. In particular, no arithmetic
angle values or inequality margins are embedded. -/
private abbrev shape (fs : List Face) : Prop :=
  (∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) ∧ fs.Nodup ∧
    fs.filter (fun f => hasVertex f 0) = [(0,1,2), (0,1,3), (0,2,3)] ∧
    fs.filter (fun f => hasVertex f 1) = [(0,1,2), (0,1,3), (1,2,4), (1,3,4)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
private theorem shape_ids (t : Fin 1249) (ht : t.val ∈ [0,18,20,45,78,79,101]) :
    shape (faces t) := by
  have eq : t = 0 ∨ t = 18 ∨ t = 20 ∨ t = 45 ∨ t = 78 ∨ t = 79 ∨ t = 101 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [Fin.ext_iff]
    exact ht
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem two_stars {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    (hs : shape fs) (bounds : SevenBounds) : False := by
  obtain ⟨hc,nd,star0,star1⟩ := hs
  have e0 := Turn18.angle_sum_list hp hc nd 0
  have e1 := Turn18.angle_sum_list hp hc nd 1
  rw [star0] at e0
  rw [star1] at e1
  norm_num [others] at e0 e1
  rw [cosGap_symm p 1 2 0,cosGap_symm p 1 3 0] at e1
  have visible {f : Face} (h : f ∈ [(0,1,2), (0,1,3), (1,2,4), (1,3,4)]) : f ∈ fs := by
    rw [← star1] at h
    exact (List.mem_filter.mp h).1
  have h012 : (0,1,2) ∈ fs := visible (by decide)
  have h013 : (0,1,3) ∈ fs := visible (by decide)
  have h023 : (0,2,3) ∈ fs := by
    have h : (0,2,3) ∈ fs.filter (fun f => hasVertex f 0) := by rw [star0]; decide
    exact (List.mem_filter.mp h).1
  have h124 : (1,2,4) ∈ fs := visible (by decide)
  have h134 : (1,3,4) ∈ fs := visible (by decide)
  have use {i j k : Fin 11} (hf : (i,j,k) ∈ fs) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
    bounds hp hf (i:=i) (j:=j) (k:=k) (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)) hij hik hjk
  have a := (use h012 (by decide) (by decide) (by decide)).1
  have b := (use h013 (by decide) (by decide) (by decide)).1
  have c := (use h023 (by decide) (by decide) (by decide)).2.1
  have d := (use h124 (by decide) (by decide) (by decide)).2.2
  have e := (use h134 (by decide) (by decide) (by decide)).2.2
  have impossible : 1871 * (2 * π) ≤ (11680 : ℝ) := by
    linarith only [a,b,c,d,e,e0,e1]
  linarith only [impossible,Real.pi_gt_d2]

theorem seven (g : ℕ) (hg : g ∈ [0,18,20,45,78,79,101]) (p : Configuration 11)
    (h : Registered.Cell g p) (bounds : SevenBounds) : False := by
  obtain ⟨t,rfl,σ,hp⟩ := h
  exact two_stars hp (shape_ids t hg) bounds

end Thomson.Graph18
#print axioms Thomson.Graph18.seven
