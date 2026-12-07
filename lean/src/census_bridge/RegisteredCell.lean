import census_bridge.CatalogDegreeTable
import census_bridge.BoundaryRegistration
import census_bridge.FaceRelabel

namespace Thomson.DelaunayHandoff.Registered
open ThreePhysicalGraphs BoundaryRegistration FaceRelabel
open CatalogDegreeTable

private theorem vertex_iff (f : Face) (i : Fin 11) :
    hasVertex f i = true ↔ ∃ k, corner f k = i := by
  simp only [hasVertex,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨k,h⟩
    fin_cases k
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem adjacent_iff (fs : List Face) (i j : Fin 11) :
    j ∈ neighbors fs i ↔ i ≠ j ∧ ∃ f ∈ fs, (∃ k, corner f k=i) ∧ ∃ k, corner f k=j := by
  simp [neighbors,List.any_eq_true,vertex_iff]

private theorem corner_forward {s d : Face} {σ : Equiv.Perm (Fin 11)} {τ : Equiv.Perm (Fin 3)}
    (h : ∀ k, σ (corner d k) = corner s (τ k)) {v : Fin 11}
    (hv : ∃ k, corner d k=v) : ∃ k, corner s k=σ v := by
  obtain ⟨k,rfl⟩ := hv
  exact ⟨τ k,(h k).symm⟩

/-- The very same permutation maps each archived neighbor to a distinct neighbor
of the corresponding physical site. This suffices to transport the degree upper bound. -/
theorem degree_le_of_match {fs gs : List Face} {σ : Equiv.Perm (Fin 11)}
    (m : Matches fs gs σ) (v : Fin 11) :
    (neighbors gs v).card ≤ (neighbors fs (σ v)).card := by
  apply Finset.card_le_card_of_injOn (f:=σ)
  · intro j hj
    obtain ⟨ne,f,hf,vi,vj⟩ := (adjacent_iff gs v j).1 hj
    obtain ⟨τ,h⟩ := m.reorder ⟨f,hf⟩
    exact (adjacent_iff fs (σ v) (σ j)).2
      ⟨σ.injective.ne ne,_,(m.fromArchive ⟨f,hf⟩).property,corner_forward h vi,corner_forward h vj⟩
  · exact σ.injective.injOn

/-- The one common labeling transports the entire physical face complex.
The integer ID is in the same namespace used by global_of_external_physical. -/
def Cell (g : ℕ) (p : Configuration 11) : Prop :=
  ∃ t : Fin 1249, t.val = g ∧ ∃ σ : Equiv.Perm (Fin 11), physical (p ∘ σ) (faces t)

theorem place_one {p : Configuration 11} (hc : Competitive p)
    (caps : CapChain.PhysicalPrices comparisonU) (ceilings : CoveringRadius.PhysicalRows comparisonU)
    {fs : List Face} (mesh : BoundaryMesh p fs) (maxDeg : ∀ i, (neighbors fs i).card ≤ 6)
    {t : Fin 1249} {σ : Equiv.Perm (Fin 11)} (ident : Matches fs (faces t) σ) :
    t.val ∈ degreeSixIds.toFinset ∧ Cell t.val p := by
  obtain ⟨hs,hn,st,he⟩ := hc
  obtain ⟨r,rad,hr⟩ := CoveringRadius.finite_radius_for_competitor caps ceilings p hs hn st he
  have cap := CapChain.pair_cap_of_stationary caps p hs hn st he
  have ps := physical_of_mesh mesh hs hn (fun i j hij => (cap i j hij).le) rad hr.le
  exact ⟨mem_degreeSixIds (fun i => (degree_le_of_match ident i).trans (maxDeg (σ i))),
    t,rfl,σ,physical_transport ident ps⟩

/-- Only existential geometric inputs are used. In particular there is no energy
receipt for any of the 44 graph cells in this implication. -/
theorem geom {Inside Cap : Configuration 11 → Prop}
    (Triangulates : Configuration 11 → List Face → Prop)
    (caps : CapChain.PhysicalPrices comparisonU) (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (triangulate : ∀ p, Competitive p → Cap p → ¬ Inside p →
      ∃ fs, Triangulates p fs ∧ BoundaryMesh p fs)
    (degree : ∀ p fs, Competitive p → Cap p → ¬ Inside p → Triangulates p fs → BoundaryMesh p fs →
      ∀ i, (neighbors fs i).card ≤ 6)
    (catalog : ∀ p fs, Competitive p → Cap p → ¬ Inside p → Triangulates p fs → BoundaryMesh p fs →
      ∃ (t : Fin 1249) (σ : Equiv.Perm (Fin 11)), Nonempty (Matches fs (faces t) σ)) :
    ∀ p, OnUnitSphere p → NoCollisions p → Stationary p → energy p ≤ comparisonU →
      Cap p → ¬ Inside p → ∃ g ∈ degreeSixIds.toFinset, Cell g p := by
  intro p hp hn st he cap out
  have c : Competitive p := ⟨hp,hn,st,he⟩
  obtain ⟨fs,tri,mesh⟩ := triangulate p c cap out
  obtain ⟨t,σ,⟨m⟩⟩ := catalog p fs c cap out tri mesh
  exact ⟨t.val,place_one c caps ceilings mesh (degree p fs c cap out tri mesh) m⟩

/-- Type-check the geometry conclusion at the production global theorem. The root
comparison and the two families of graph prices are explicit, independent premises. -/
theorem global_from_mesh_and_prices (root : Configuration 11)
    {Inside Cap : Configuration 11 → Prop} (Triangulates : Configuration 11 → List Face → Prop)
    (caps : CapChain.PhysicalPrices comparisonU) (ceilings : CoveringRadius.PhysicalRows comparisonU)
    (triangulate : ∀ p, Competitive p → Cap p → ¬ Inside p →
      ∃ fs, Triangulates p fs ∧ BoundaryMesh p fs)
    (degree : ∀ p fs, Competitive p → Cap p → ¬ Inside p → Triangulates p fs → BoundaryMesh p fs →
      ∀ i, (neighbors fs i).card ≤ 6)
    (catalog : ∀ p fs, Competitive p → Cap p → ¬ Inside p → Triangulates p fs → BoundaryMesh p fs →
      ∃ (t : Fin 1249) (σ : Equiv.Perm (Fin 11)), Nonempty (Matches fs (faces t) σ))
    (hr : OnUnitSphere root) (hn : NoCollisions root) (hu : energy root ≤ comparisonU)
    (cap : ∀ p, Competitive p → Cap p)
    (inner : ∀ p, Competitive p → Cap p → Inside p → energy root ≤ energy p)
    (active : ∀ g ∈ activeIds.toFinset, ∀ p, Competitive p → Cap p → ¬ Inside p → Cell g p → False)
    (earlier : ∀ g ∈ earlierIds.toFinset, ∀ p, Competitive p → Cap p → ¬ Inside p → Cell g p → False) :
    IsGlobalMinimum root :=
  global_of_external_physical root comparisonU Inside Cap Cell hr hn hu
    (fun p s n t e => cap p ⟨s,n,t,e⟩)
    (geom Triangulates caps ceilings triangulate degree catalog)
    (fun p s n t e => inner p ⟨s,n,t,e⟩)
    (fun g hg p s n t e => active g hg p ⟨s,n,t,e⟩)
    (fun g hg p s n t e => earlier g hg p ⟨s,n,t,e⟩)

end Thomson.DelaunayHandoff.Registered
#print axioms Thomson.DelaunayHandoff.Registered.degree_le_of_match
#print axioms Thomson.DelaunayHandoff.Registered.place_one
#print axioms Thomson.DelaunayHandoff.Registered.geom
#print axioms Thomson.DelaunayHandoff.Registered.global_from_mesh_and_prices
