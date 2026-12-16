import PairModel

/-! Structured removal of the distinguished pair from the ordered-triple measure.
The 9 neighbors × 6 orientations are injected in the 990 ordered distinct triples.
The unnormalized complement is therefore positive with removal factor 3/55
when the distinguished measure has mass one. -/

namespace Thomson.PairModel
open Thomson.CapHigh Thomson.Sem Thomson.DualCert Finset
noncomputable section

abbrev Site := Fin 11
def sites (i j : Site) := univ.filter fun k : Site => i ≠ k ∧ j ≠ k
def triples := univ.filter dst
def source (i j : Site) := (sites i j) ×ˢ (univ : Finset (Fin 6))

def place (i j : Site) (a : Site × Fin 6) : T3 :=
  ![(i,j,a.1),(i,a.1,j),(j,i,a.1),(j,a.1,i),(a.1,i,j),(a.1,j,i)] a.2

def retrieve (i j : Site) (x : T3) : Site × Fin 6 :=
  if x.1 = i then
    if x.2.1 = j then (x.2.2, 0) else (x.2.1, 1)
  else if x.1 = j then
    if x.2.1 = i then (x.2.2, 2) else (x.2.1, 3)
  else if x.2.1 = i then (x.1, 4) else (x.1, 5)

def removed (i j : Site) := (source i j).image (place i j)

theorem mem_source {i j : Site} {a : Site × Fin 6} :
    a ∈ source i j ↔ i ≠ a.1 ∧ j ≠ a.1 := by simp [source, sites]

theorem inj_place {i j : Site} (hij : i ≠ j) :
    Set.InjOn (place i j) (source i j : Set (Site × Fin 6)) := by
  have hh : ∀ x ∈ source i j, retrieve i j (place i j x) = x := by
    rintro ⟨k,u⟩ hx
    obtain ⟨hi,hj⟩ := mem_source.mp hx
    change i ≠ k at hi
    change j ≠ k at hj
    fin_cases u <;> simp [place,retrieve,hi,hj,Ne.symm hi,Ne.symm hj,hij,Ne.symm hij]
  intro a ha b hb h
  calc a = retrieve i j (place i j a) := (hh a ha).symm
       _ = retrieve i j (place i j b) := congrArg (retrieve i j) h
       _ = b := hh b hb

theorem removed_subset {i j : Site} (hij : i ≠ j) :
    removed i j ⊆ triples := by
  intro x hx
  obtain ⟨⟨k,u⟩, hs, rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj⟩ := mem_source.mp hs
  change i ≠ k at hi
  change j ≠ k at hj
  fin_cases u <;> simp [triples,place,dst,hi,hj,Ne.symm hi,Ne.symm hj,hij,Ne.symm hij]

theorem removed_count {i j : Site} (hij : i ≠ j) :
    (removed i j).card = 54 := by
  have hc : (sites i j).card = 9 := by
    have hf : sites i j = (univ.filter fun k => i ≠ j ∧ i ≠ k ∧ j ≠ k) := by
      ext k
      simp [sites,hij]
    rw [hf, card_dst,if_pos hij]
  rw [removed,card_image_of_injOn (inj_place hij),source,card_product,hc]
  simp

theorem triple_partition {i j : Site} (hij : i ≠ j) (F : T3 → ℝ) :
    (∑ x ∈ triples, F x) / 990 - 3/55 * ((∑ a ∈ source i j, F (place i j a)) / 54) =
    (∑ x ∈ triples \ removed i j, F x) / 990 := by
  have h := sum_sdiff (f := F) (removed_subset hij)
  have hi : (∑ x ∈ removed i j, F x) = ∑ a ∈ source i j, F (place i j a) :=
    sum_image (inj_place hij)
  rw [hi] at h
  linarith

theorem remaining_psd {i j : Site} (hij : i ≠ j) (f : T3 → ℝ) (v : ℕ → T3 → ℝ)
    (hf : ∀ x ∈ triples, 0 ≤ f x) (n : ℕ) :
    PSDn (fun a b => mat triples f v a b / 990 -
      3/55 * (mat (source i j) (fun t => f (place i j t))
        (fun k t => v k (place i j t)) a b / 54)) n := by
  have hh : (fun a b => mat triples f v a b / 990 -
      3/55 * (mat (source i j) (fun t => f (place i j t))
        (fun k t => v k (place i j t)) a b / 54)) =
      mat (triples \ removed i j) (fun x => f x / 990) v := by
    funext a b
    simp only [mat]
    rw [triple_partition hij (fun x => f x * v a x * v b x), Finset.sum_div]
    apply sum_congr rfl
    intro t ht
    ring
  rw [hh]
  exact mat_psd _ _ _ _ fun x hx => div_nonneg (hf x (mem_sdiff.mp hx).1) (by norm_num)

def gram (p : Configuration 11) (x : T3) : ℝ :=
  let a := dt p (x.1,x.2.1)
  let b := dt p (x.1,x.2.2)
  let c := dt p (x.2.1,x.2.2)
  1 + 2*a*b*c - a^2 - b^2 - c^2

theorem physical_gram {p : Configuration 11} (hs : OnUnitSphere p) (x : T3) :
    0 ≤ gram p x := by
  have hu : ∀ i, Thomson.StarInst.dot3 (p i) (p i) = 1 :=
    fun i => by simpa [Thomson.StarInst.dot3, sq] using hs i
  exact gram_det_nonneg _ _ _ (hu x.1) (hu x.2.1) (hu x.2.2)

theorem feature_box {p : Configuration 11} (hs : OnUnitSphere p)
    (x : T3) (k : K3) :
    |m3 k (dt p (x.1,x.2.1)) (dt p (x.1,x.2.2)) (dt p (x.2.1,x.2.2))| ≤ 1 := by
  have hm (a : Edge) (j : ℕ) : |cheb j (dt p a)| ≤ 1 :=
    cheb_abs_le _ (abs_le.mpr (dot_bounds (hs _) (hs _))) j
  unfold m3
  rw [abs_mul, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (hm _ _) (abs_nonneg _) (hm _ _))
    (abs_nonneg _) (hm _ _)

theorem marked_triple_rows {p : Configuration 11} (hs : OnUnitSphere p)
    {i j : Site} {a b : ℝ} (hl : a ≤ dt p (i,j)) (hh : dt p (i,j) ≤ b)
    (v : ℕ → Site → ℝ) (n : ℕ) :
    PSDn (mat (sites i j) (fun _ => 1 / 18) v) n ∧
    PSDn (mat (sites i j) (fun k => gram p (i,j,k) / 18) v) n ∧
    PSDn (mat (sites i j) (fun _ => (dt p (i,j) - a) / 18) v) n ∧
    PSDn (mat (sites i j) (fun _ => (b - dt p (i,j)) / 18) v) n ∧
    PSDn (mat (sites i j) (fun _ => ((dt p (i,j) - a) * (b - dt p (i,j))) / 18) v) n ∧
    PSDn (mat (sites i j) (fun k => (1 - dt p (i,k)^2) / 18) v) n := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply mat_psd; intro k _; apply div_nonneg _ (by norm_num)
  · norm_num
  · exact physical_gram hs _
  · exact sub_nonneg.mpr hl
  · exact sub_nonneg.mpr hh
  · exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  · have h : -1 ≤ dt p (i,k) ∧ dt p (i,k) ≤ 1 := dot_bounds (hs i) (hs k)
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]

#print axioms inj_place
#print axioms removed_count
#print axioms triple_partition
#print axioms remaining_psd
#print axioms physical_gram
#print axioms feature_box
#print axioms marked_triple_rows
end
end Thomson.PairModel
