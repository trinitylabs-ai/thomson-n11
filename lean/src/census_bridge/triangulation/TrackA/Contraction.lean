import census_bridge.triangulation.TrackA.ContractibleEdge
import Mathlib.Tactic

/-!
# Track A: Edge contraction preserves `SimplicialSphere` (`V ≥ 5`)

Given a `SimplicialSphere (m + 1) F` (`m ≥ 4`) and a contractible edge `{v₀.castSucc, Fin.last m}`
with common neighbors `a₀.castSucc, b₀.castSucc`, contracting `Fin.last m` onto `v₀.castSucc`
yields `contractFaces v₀ F : Triangulation m` satisfying `SimplicialSphere m`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset

/-- Map `Fin (m + 1) → Fin m` sending `Fin.last m` to `v₀` and `x.castSucc` to `x`. -/
def contractMap {m : ℕ} (v₀ : Fin m) (x : Fin (m + 1)) : Fin m :=
  if h : x.val < m then ⟨x.val, h⟩ else v₀

@[simp] lemma contractMap_castSucc {m : ℕ} (v₀ x : Fin m) :
    contractMap v₀ x.castSucc = x := by
  simp [contractMap, x.isLt]

@[simp] lemma contractMap_last {m : ℕ} (v₀ : Fin m) :
    contractMap v₀ (Fin.last m) = v₀ := by
  simp [contractMap]

lemma contractMap_eq_iff {m : ℕ} (v₀ : Fin m) (x y : Fin (m + 1)) :
    contractMap v₀ x = contractMap v₀ y ↔
      x = y ∨ (x = v₀.castSucc ∧ y = Fin.last m) ∨ (x = Fin.last m ∧ y = v₀.castSucc) := by
  cases x using Fin.lastCases with
  | last =>
    cases y using Fin.lastCases with
    | last => simp
    | cast y' =>
      simp only [contractMap_last, contractMap_castSucc]
      constructor
      · intro h; subst h; right; right; exact ⟨trivial, rfl⟩
      · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
        · exact (Fin.castSucc_ne_last y' h.symm).elim
        · exact (Fin.castSucc_ne_last v₀ h.symm).elim
        · exact (Fin.castSucc_inj.mp h).symm
  | cast x' =>
    cases y using Fin.lastCases with
    | last =>
      simp only [contractMap_castSucc, contractMap_last]
      constructor
      · intro h; subst h; right; left; exact ⟨rfl, trivial⟩
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact (Fin.castSucc_ne_last x' h).elim
        · exact Fin.castSucc_inj.mp h
        · exact (Fin.castSucc_ne_last x' h).elim
    | cast y' =>
      simp only [contractMap_castSucc, Fin.castSucc_inj]
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact (Fin.castSucc_ne_last y' h).elim
        · exact (Fin.castSucc_ne_last x' h).elim

lemma contractMap_injOn_not_last {m : ℕ} (v₀ : Fin m) {s : Finset (Fin (m + 1))}
    (h : Fin.last m ∉ s) : Set.InjOn (contractMap v₀) (s : Set (Fin (m + 1))) := by
  intro x hx y hy hxy
  rcases (contractMap_eq_iff v₀ x y).mp hxy with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact (h hy).elim
  · exact (h hx).elim

lemma contractMap_injOn_not_v {m : ℕ} (v₀ : Fin m) {s : Finset (Fin (m + 1))}
    (h : v₀.castSucc ∉ s) : Set.InjOn (contractMap v₀) (s : Set (Fin (m + 1))) := by
  intro x hx y hy hxy
  rcases (contractMap_eq_iff v₀ x y).mp hxy with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
  · rfl
  · exact (h hx).elim
  · exact (h hy).elim

/-- The face complex obtained by deleting the faces containing `{v₀.castSucc, Fin.last m}`
and merging `Fin.last m` into `v₀.castSucc`. -/
def contractFaces {m : ℕ} (v₀ : Fin m) (F : Triangulation (m + 1)) : Triangulation m :=
  (F.filter (fun f => ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f))).image
    (fun f => f.image (contractMap v₀))

/-! ### 1. A 3-cycle inside a single link cycle must be the whole link cycle -/

private lemma three_cycle_in_link_forces_eq {n d : ℕ} {F : Triangulation n} {x : Fin n}
    (hd : 3 ≤ d) {c : Fin d ↪ Fin n} (hcx : ∀ i : Fin d, c i ≠ x)
    (hlink : linkEdges F x = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (e1 : ({p, q} : Finset (Fin n)) ∈ linkEdges F x)
    (e2 : ({q, r} : Finset (Fin n)) ∈ linkEdges F x)
    (e3 : ({r, p} : Finset (Fin n)) ∈ linkEdges F x) :
    linkVerts F x = {p, q, r} := by
  have hlv : linkVerts F x = Finset.univ.image c := linkVerts_eq_image_cycle hd hcx hlink
  -- Find indices `ip, iq, ir : Fin d` for `p, q, r` from `e1, e2, e3`.
  have find_adj : ∀ {u w : Fin n}, u ≠ w → ({u, w} : Finset (Fin n)) ∈ linkEdges F x →
      ∃ i j : Fin d, c i = u ∧ c j = w ∧ (j = nextFin (by omega) i ∨ i = nextFin (by omega) j) := by
    intro u w huw he
    rw [hlink] at he
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
    have hu : u ∈ ({c k, c (nextFin (by omega) k)} : Finset (Fin n)) := by rw [hk]; simp
    have hw : w ∈ ({c k, c (nextFin (by omega) k)} : Finset (Fin n)) := by rw [hk]; simp
    simp only [mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with h' | h'
    · exact (huw h'.symm).elim
    · exact ⟨k, nextFin (by omega) k, rfl, h'.symm, Or.inl rfl⟩
    · exact ⟨nextFin (by omega) k, k, rfl, h'.symm, Or.inr rfl⟩
    · exact (huw h'.symm).elim
  obtain ⟨ip, iq, hcp, hcq, hadj1⟩ := find_adj hpq e1
  obtain ⟨iq', ir, hcq', hcr, hadj2⟩ := find_adj hqr e2
  obtain ⟨ir', ip', hcr', hcp', hadj3⟩ := find_adj hpr.symm e3
  have hiq : iq' = iq := c.injective (hcq'.trans hcq.symm)
  have hir : ir' = ir := c.injective (hcr'.trans hcr.symm)
  have hip : ip' = ip := c.injective (hcp'.trans hcp.symm)
  rw [hiq] at hadj2
  rw [hir, hip] at hadj3
  have hip_ne_iq : ip ≠ iq := fun h' => hpq (hcp.symm.trans (by rw [h']; exact hcq))
  have hip_ne_ir : ip ≠ ir := fun h' => hpr (hcp.symm.trans (by rw [h']; exact hcr))
  have hiq_ne_ir : iq ≠ ir := fun h' => hqr (hcq.symm.trans (by rw [h']; exact hcr))
  -- Helper: `nextFin^3 i = i` forces `d = 3`.
  have next3_eq : ∀ i : Fin d,
      nextFin (by omega) (nextFin (by omega) (nextFin (by omega) i)) = i → d = 3 := by
    intro i h3
    have hval := congrArg Fin.val h3
    simp only [nextFin] at hval
    have hmod : (i.val + 3) % d = i.val := by
      rw [show i.val + 3 = (i.val + 1) + 1 + 1 by omega]
      simpa only [Nat.mod_add_mod] using hval
    have hi := i.isLt
    by_contra hne
    have h4 : 4 ≤ d := by omega
    by_cases hlt : i.val + 3 < d
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hsub : (i.val + 3) % d = i.val + 3 - d := by
        have h1' : i.val + 3 = (i.val + 3 - d) + d := by omega
        conv_lhs => rw [h1']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod; omega
  -- From `hadj1, hadj2, hadj3`, `nextFin` must cycle `ip → iq → ir → ip` (or reverse), forcing `d = 3`.
  have hd3 : d = 3 := by
    rcases hadj1 with h1 | h1
    · rcases hadj2 with h2 | h2
      · rcases hadj3 with h3 | h3
        · exact next3_eq ip (by rw [← h1, ← h2, ← h3])
        · exact (hiq_ne_ir (h1.trans h3.symm)).elim
      · have hstep := congrArg (prevFin (by omega)) (h1.symm.trans h2)
        rw [prevFin_nextFin, prevFin_nextFin] at hstep
        exact (hip_ne_ir hstep).elim
    · rcases hadj2 with h2 | h2
      · exact (hip_ne_ir (h1.trans h2.symm)).elim
      · rcases hadj3 with h3 | h3
        · exact (hip_ne_iq (h3.trans h2.symm)).elim
        · exact next3_eq ir (by rw [← h2, ← h1, ← h3])
  -- Since `d = 3`, `(linkVerts F x).card = 3`, and `{p, q, r} ⊆ linkVerts F x` has card 3!
  have hsub : ({p, q, r} : Finset (Fin n)) ⊆ linkVerts F x := by
    rw [hlv]
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨ip, Finset.mem_univ _, hcp⟩
    · exact Finset.mem_image.mpr ⟨iq, Finset.mem_univ _, hcq⟩
    · exact Finset.mem_image.mpr ⟨ir, Finset.mem_univ _, hcr⟩
  have hcard_lv : (linkVerts F x).card = 3 := by
    rw [hlv, Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_fin, hd3]
  have hcard_pqr : ({p, q, r} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Closed-tetrahedron obstruction: for `n ≥ 5`, no 4 distinct vertices can span all 4 faces
of a tetrahedron inside a `SimplicialSphere n F`. -/
theorem no_closed_tetrahedron {n : ℕ} (hn5 : 5 ≤ n) {F : Triangulation n}
    (h : SimplicialSphere n F) {v w a b : Fin n}
    (hvw : v ≠ w) (hva : v ≠ a) (hvb : v ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (f1 : ({v, w, a} : Finset (Fin n)) ∈ F)
    (f2 : ({v, w, b} : Finset (Fin n)) ∈ F)
    (f3 : ({v, a, b} : Finset (Fin n)) ∈ F)
    (f4 : ({w, a, b} : Finset (Fin n)) ∈ F) : False := by
  let T : Finset (Fin n) := {v, w, a, b}
  have mem_link_of_face : ∀ {x y z : Fin n}, x ≠ y → x ≠ z → ({x, y, z} : Finset (Fin n)) ∈ F →
      ({y, z} : Finset (Fin n)) ∈ linkEdges F x := by
    intro x y z hxy hxz hf
    simp only [linkEdges, mem_image, mem_filter]
    refine ⟨{x, y, z}, ⟨hf, by simp⟩, ?_⟩
    ext u
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hux, rfl | rfl | rfl⟩
      · exact (hux rfl).elim
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨hxy.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
  have hclosed : ∀ x ∈ T, linkVerts F x ⊆ T := by
    intro x hx
    obtain ⟨d, hd, c, hcx, hlink⟩ := h.link_single_cycle x
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hlv := three_cycle_in_link_forces_eq hd hcx hlink hwa hwb hab
        (mem_link_of_face hvw hva f1) (mem_link_of_face hva hvb f3)
        (by simpa [Finset.pair_comm] using mem_link_of_face hvw hvb f2)
      rw [hlv]; intro u hu; simp only [T, mem_insert, mem_singleton] at hu ⊢; tauto
    · have hlv := three_cycle_in_link_forces_eq hd hcx hlink hva hvb hab
        (mem_link_of_face hvw.symm hwa (by convert f1 using 1; ext u; simp; tauto))
        (mem_link_of_face hwa hwb f4)
        (by simpa [Finset.pair_comm] using mem_link_of_face hvw.symm hwb (by convert f2 using 1; ext u; simp; tauto))
      rw [hlv]; intro u hu; simp only [T, mem_insert, mem_singleton] at hu ⊢; tauto
    · have hlv := three_cycle_in_link_forces_eq hd hcx hlink hvw hvb hwb
        (mem_link_of_face hva.symm hwa.symm (by convert f1 using 1; ext u; simp; tauto))
        (mem_link_of_face hwa.symm hab (by convert f4 using 1; ext u; simp; tauto))
        (by simpa [Finset.pair_comm] using mem_link_of_face hva.symm hab (by convert f3 using 1; ext u; simp; tauto))
      rw [hlv]; intro u hu; simp only [T, mem_insert, mem_singleton] at hu ⊢; tauto
    · have hlv := three_cycle_in_link_forces_eq hd hcx hlink hvw hva hwa
        (mem_link_of_face hvb.symm hwb.symm (by convert f2 using 1; ext u; simp; tauto))
        (mem_link_of_face hwb.symm hab.symm (by convert f4 using 1; ext u; simp; tauto))
        (by simpa [Finset.pair_comm] using mem_link_of_face hvb.symm hab.symm (by convert f3 using 1; ext u; simp; tauto))
      rw [hlv]; intro u hu; simp only [T, mem_insert, mem_singleton] at hu ⊢; tauto
  -- By connectivity, every `u : Fin n` lies in `T`.
  have hall : ∀ u : Fin n, u ∈ T := by
    intro u
    have hpath := h.connected v u
    induction hpath with
    | refl => simp [T]
    | @tail x y _ hstep ih =>
      exact hclosed x ih ((mem_linkVerts_iff_edge h x y).mpr hstep)
  have hcard : n ≤ T.card := by
    have : (Finset.univ : Finset (Fin n)) ⊆ T := fun u _ => hall u
    simpa using Finset.card_le_card this
  have hTle : T.card ≤ 4 := by
    dsimp [T]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  omega

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.no_closed_tetrahedron
