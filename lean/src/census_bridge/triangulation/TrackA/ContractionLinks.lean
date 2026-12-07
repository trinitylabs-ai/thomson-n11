import census_bridge.triangulation.TrackA.ContractionIncidence
import Mathlib.Tactic

/-!
# Track A: Single-cycle vertex links under contraction & `SimplicialSphere` preservation

Proves Condition 3 (`link_single_cycle_contractFaces`) for `contractFaces v₀ F` and assembles
`simplicialSphere_contractFaces : SimplicialSphere m (contractFaces v₀ F)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup

open Finset

/-! ### 1. Cycle rotation, reversal, and normalization at an edge -/

private lemma rotate_cycle {n d : ℕ} {F : Triangulation n} {x : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n} (hcx : ∀ i : Fin d, c i ≠ x)
    (hlink : linkEdges F x = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    (k : Fin d) :
    ∃ c' : Fin d ↪ Fin n,
      c' ⟨0, by omega⟩ = c k ∧
      (∀ i : Fin d, c' i = c ⟨(i.val + k.val) % d, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i : Fin d, c' i ≠ x) ∧
      linkEdges F x = Finset.univ.image (fun i : Fin d =>
        ({c' i, c' (nextFin (by omega) i)} : Finset (Fin n))) := by
  let rot : Fin d → Fin d := fun i => ⟨(i.val + k.val) % d, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : Function.Injective rot := by
    intro i j heq
    have hv := congrArg Fin.val heq
    simp only [rot] at hv
    have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
    have hmod : (i.val + k.val) % d = (j.val + k.val) % d := hv
    have hdiff : ∀ a b : ℕ, a < d → b < d → (a + k.val) % d = (b + k.val) % d → a = b := by
      intro a b ha hb h
      by_cases h1 : a + k.val < d <;> by_cases h2 : b + k.val < d
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
      · rw [Nat.mod_eq_of_lt h1] at h
        have hsub : (b + k.val) % d = b + k.val - d := by
          have : b + k.val = (b + k.val - d) + d := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h; omega
      · rw [Nat.mod_eq_of_lt h2] at h
        have hsub : (a + k.val) % d = a + k.val - d := by
          have : a + k.val = (a + k.val - d) + d := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h; omega
      · have hs1 : (a + k.val) % d = a + k.val - d := by
          have : a + k.val = (a + k.val - d) + d := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hs2 : (b + k.val) % d = b + k.val - d := by
          have : b + k.val = (b + k.val - d) + d := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hs1, hs2] at h; omega
    exact Fin.ext (hdiff i.val j.val hi hj hmod)
  let c' : Fin d ↪ Fin n := ⟨fun i => c (rot i), c.injective.comp hrot_inj⟩
  have hnext : ∀ i : Fin d, rot (nextFin (by omega) i) = nextFin (by omega) (rot i) := by
    intro i; ext; simp only [rot, nextFin]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  refine ⟨c', ?_, fun _ => rfl, fun i => hcx (rot i), ?_⟩
  · simp only [c', Function.Embedding.coeFn_mk, rot]
    congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
  · rw [hlink]
    ext e
    simp only [mem_image, mem_univ, true_and, c', Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, rfl⟩
      have hsurj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrot_inj
      obtain ⟨i, rfl⟩ := hsurj j
      exact ⟨i, by rw [hnext]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨rot i, by rw [hnext]⟩

private lemma reverse_cycle {n d : ℕ} {F : Triangulation n} {x : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n} (hcx : ∀ i : Fin d, c i ≠ x)
    (hlink : linkEdges F x = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n)))) :
    ∃ c' : Fin d ↪ Fin n,
      c' ⟨0, by omega⟩ = c ⟨0, by omega⟩ ∧
      c' ⟨1, by omega⟩ = c (prevFin (by omega) ⟨0, by omega⟩) ∧
      (∀ i : Fin d, c' i ≠ x) ∧
      linkEdges F x = Finset.univ.image (fun i : Fin d =>
        ({c' i, c' (nextFin (by omega) i)} : Finset (Fin n))) := by
  let rev : Fin d → Fin d := fun i => ⟨(d - i.val) % d, Nat.mod_lt _ (by omega)⟩
  have hrev_inj : Function.Injective rev := by
    intro i j heq
    have hv := congrArg Fin.val heq
    simp only [rev] at hv
    have hi := i.isLt; have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
  let c' : Fin d ↪ Fin n := ⟨fun i => c (rev i), c.injective.comp hrev_inj⟩
  have hnext : ∀ i : Fin d, nextFin (by omega) (rev (nextFin (by omega) i)) = rev i := by
    intro i; ext; simp only [rev, nextFin]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show 1 < d by omega),
        Nat.mod_eq_of_lt (show d - 1 < d by omega), Nat.sub_add_cancel (by omega),
        Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · by_cases hlast : i.val + 1 = d
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (show 1 < d by omega), Nat.mod_eq_of_lt (show d - i.val < d by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (show i.val + 1 < d by omega),
          Nat.mod_eq_of_lt (show d - (i.val + 1) < d by omega),
          Nat.mod_eq_of_lt (show d - (i.val + 1) + 1 < d by omega),
          Nat.mod_eq_of_lt (show d - i.val < d by omega)]
        omega
  refine ⟨c', ?_, ?_, fun i => hcx (rev i), ?_⟩
  · simp only [c', Function.Embedding.coeFn_mk, rev]
    congr 1; exact Fin.ext (by simp)
  · simp only [c', Function.Embedding.coeFn_mk, rev, prevFin]
    congr 1; exact Fin.ext (by simp)
  · rw [hlink]
    ext e
    simp only [mem_image, mem_univ, true_and, c', Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, rfl⟩
      have hsurj : Function.Surjective rev := Finite.injective_iff_surjective.mp hrev_inj
      obtain ⟨k, hk⟩ := hsurj j
      refine ⟨prevFin (by omega) k, ?_⟩
      rw [nextFin_prevFin, ← hk]
      have hstep := hnext (prevFin (by omega) k)
      rw [nextFin_prevFin, hk] at hstep
      rw [← hstep, Finset.pair_comm, hk]
    · rintro ⟨i, rfl⟩
      refine ⟨rev (nextFin (by omega) i), ?_⟩
      rw [hnext, Finset.pair_comm]

/-- Normalize a vertex link cycle so that a given link edge `{p, q}` appears as `(c 0, c 1)`. -/
lemma normalize_cycle_at_edge {n d : ℕ} {F : Triangulation n} {x : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n} (hcx : ∀ i : Fin d, c i ≠ x)
    (hlink : linkEdges F x = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    {p q : Fin n} (hpq : p ≠ q) (he : ({p, q} : Finset (Fin n)) ∈ linkEdges F x) :
    ∃ c' : Fin d ↪ Fin n,
      c' ⟨0, by omega⟩ = p ∧ c' ⟨1, by omega⟩ = q ∧
      (∀ i : Fin d, c' i ≠ x) ∧
      linkEdges F x = Finset.univ.image (fun i : Fin d =>
        ({c' i, c' (nextFin (by omega) i)} : Finset (Fin n))) := by
  rw [hlink] at he
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
  have hp : p ∈ ({c k, c (nextFin (by omega) k)} : Finset (Fin n)) := by rw [hk]; simp
  have hq : q ∈ ({c k, c (nextFin (by omega) k)} : Finset (Fin n)) := by rw [hk]; simp
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl
  · have hq' : q = c (nextFin (by omega) k) := hq.resolve_left hpq.symm
    obtain ⟨c1, hc1_0, hc1_def, hc1_x, hc1_link⟩ := rotate_cycle hd hcx hlink k
    refine ⟨c1, hc1_0, ?_, hc1_x, hc1_link⟩
    rw [hc1_def ⟨1, by omega⟩, hq']
    congr 1; ext; simp [nextFin, add_comm]
  · have hq' : q = c k := hq.resolve_right hpq.symm
    obtain ⟨c1, hc1_0, hc1_def, hc1_x, hc1_link⟩ := rotate_cycle hd hcx hlink (nextFin (by omega) k)
    obtain ⟨c2, hc2_0, hc2_1, hc2_x, hc2_link⟩ := reverse_cycle hd hc1_x hc1_link
    refine ⟨c2, hc2_0.trans hc1_0, ?_, hc2_x, hc2_link⟩
    rw [hc2_1, hc1_def (prevFin (by omega) ⟨0, by omega⟩), hq']
    congr 1; ext; simp only [prevFin, nextFin, zero_add]
    have hk_lt := k.isLt
    rw [Nat.mod_eq_of_lt (show d - 1 < d by omega)]
    by_cases hlast : k.val + 1 = d
    · rw [hlast, Nat.mod_self, add_zero, Nat.mod_eq_of_lt (show d - 1 < d by omega)]; omega
    · rw [Nat.mod_eq_of_lt (show k.val + 1 < d by omega)]
      have h2 : (d - 1) + (k.val + 1) = k.val + d := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]

/-! ### 2. `IsSingleCycle` for the three vertex cases under contraction -/

variable {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}

/-- Case A: any vertex `u₀ ∉ {v₀, a₀, b₀}` keeps an isomorphic link cycle of the same length. -/
lemma link_single_cycle_other (S : ContractibleSetup F v₀ a₀ b₀)
    {u₀ : Fin m} (huv : u₀ ≠ v₀) (hua : u₀ ≠ a₀) (hub : u₀ ≠ b₀) :
    IsSingleCycle (contractFaces v₀ F) u₀ := by
  let u := u₀.castSucc
  obtain ⟨d, hd, c, hcu, hlink⟩ := S.hSphere.link_single_cycle u
  have hlv : linkVerts F u = Finset.univ.image c := linkVerts_eq_image_cycle hd hcu hlink
  -- `u` is not adjacent to both `v₀.castSucc` and `Fin.last m`.
  have hnotboth : ¬ (v₀.castSucc ∈ linkVerts F u ∧ Fin.last m ∈ linkVerts F u) := by
    rintro ⟨hv, hw⟩
    have hv' : u ∈ linkVerts F v₀.castSucc :=
      (mem_linkVerts_iff_edge S.hSphere v₀.castSucc u).mpr
        (by simpa [Finset.pair_comm] using (mem_linkVerts_iff_edge S.hSphere u v₀.castSucc).mp hv)
    have hw' : u ∈ linkVerts F (Fin.last m) :=
      (mem_linkVerts_iff_edge S.hSphere (Fin.last m) u).mpr
        (by simpa [Finset.pair_comm] using (mem_linkVerts_iff_edge S.hSphere u (Fin.last m)).mp hw)
    rcases S.hcommon u hv' hw' with h1 | h2
    · exact hua (Fin.castSucc_inj.mp h1)
    · exact hub (Fin.castSucc_inj.mp h2)
  have hinj_c : Function.Injective (fun i : Fin d => contractMap v₀ (c i)) := by
    intro i j heq
    rcases (contractMap_eq_iff v₀ (c i) (c j)).mp heq with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact c.injective h1
    · exfalso; exact hnotboth ⟨by rw [← h1, hlv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        by rw [← h2, hlv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · exfalso; exact hnotboth ⟨by rw [← h2, hlv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
        by rw [← h1, hlv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let c' : Fin d ↪ Fin m := ⟨fun i => contractMap v₀ (c i), hinj_c⟩
  refine ⟨d, hd, c', ?_, ?_⟩
  · intro i heq
    dsimp [c'] at heq
    cases hci : c i using Fin.lastCases with
    | last => rw [hci, contractMap_last] at heq; exact huv heq.symm
    | cast y => rw [hci, contractMap_castSucc] at heq; subst heq; exact hcu i hci
  · -- Show `linkEdges (contractFaces v₀ F) u₀ = (linkEdges F u).image (·.image (contractMap v₀))`.
    have hle_eq : linkEdges (contractFaces v₀ F) u₀ =
        (linkEdges F u).image (fun e => e.image (contractMap v₀)) := by
      ext e'
      simp only [linkEdges, contractFaces, mem_image, mem_filter]
      constructor
      · rintro ⟨_, ⟨⟨f, ⟨hfF, hnotvw⟩, rfl⟩, hu₀⟩, rfl⟩
        have huf : u ∈ f := by
          obtain ⟨y, hyf, hyu⟩ := Finset.mem_image.mp hu₀
          cases y using Fin.lastCases with
          | last => rw [contractMap_last] at hyu; exact (huv hyu.symm).elim
          | cast y' => rw [contractMap_castSucc] at hyu; subst hyu; exact hyf
        have hinj_f : Set.InjOn (contractMap v₀) (f : Set (Fin (m + 1))) := by
          by_cases hw : Fin.last m ∈ f
          · exact contractMap_injOn_not_v v₀ (fun hv => hnotvw ⟨hv, hw⟩)
          · exact contractMap_injOn_not_last v₀ hw
        refine ⟨f.erase u, ⟨f, ⟨hfF, huf⟩, rfl⟩, ?_⟩
        ext z
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨y, ⟨hyu, hyf⟩, rfl⟩
          refine ⟨?_, ⟨y, hyf, rfl⟩⟩
          intro heq
          exact hyu (hinj_f hyf huf (heq.trans (contractMap_castSucc v₀ u₀).symm))
        · rintro ⟨hzu, ⟨y, hyf, rfl⟩⟩
          refine ⟨y, ⟨?_, hyf⟩, rfl⟩
          intro hyu; subst hyu; exact hzu (contractMap_castSucc v₀ u₀)
      · rintro ⟨_, ⟨f, ⟨hfF, huf⟩, rfl⟩, rfl⟩
        have hnotvw : ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f) := by
          rintro ⟨hv, hw⟩
          have hmem : f ∈ incidentFaces F {v₀.castSucc, Fin.last m} := by
            refine Finset.mem_filter.mpr ⟨hfF, fun z hz => ?_⟩
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [S.incident_vw_eq] at hmem
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · simp only [u, mem_insert, mem_singleton] at huf
            rcases huf with h1 | h2 | h3
            · exact huv (Fin.castSucc_inj.mp h1)
            · exact Fin.castSucc_ne_last u₀ h2
            · exact hua (Fin.castSucc_inj.mp h3)
          · simp only [u, mem_insert, mem_singleton] at huf
            rcases huf with h1 | h2 | h3
            · exact huv (Fin.castSucc_inj.mp h1)
            · exact Fin.castSucc_ne_last u₀ h2
            · exact hub (Fin.castSucc_inj.mp h3)
        have hinj_f : Set.InjOn (contractMap v₀) (f : Set (Fin (m + 1))) := by
          by_cases hw : Fin.last m ∈ f
          · exact contractMap_injOn_not_v v₀ (fun hv => hnotvw ⟨hv, hw⟩)
          · exact contractMap_injOn_not_last v₀ hw
        refine ⟨f.image (contractMap v₀),
          ⟨⟨f, ⟨hfF, hnotvw⟩, rfl⟩, Finset.mem_image.mpr ⟨u, huf, contractMap_castSucc v₀ u₀⟩⟩, ?_⟩
        ext z
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨hzu, ⟨y, hyf, rfl⟩⟩
          refine ⟨y, ⟨?_, hyf⟩, rfl⟩
          intro hyu; subst hyu; exact hzu (contractMap_castSucc v₀ u₀)
        · rintro ⟨y, ⟨hyu, hyf⟩, rfl⟩
          refine ⟨?_, ⟨y, hyf, rfl⟩⟩
          intro heq
          exact hyu (hinj_f hyf huf (heq.trans (contractMap_castSucc v₀ u₀).symm))
    rw [hle_eq, hlink]
    ext e'
    simp only [mem_image, mem_univ, true_and, c', Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, by simp⟩

end Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup
