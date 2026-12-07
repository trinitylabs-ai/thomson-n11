import census_bridge.triangulation.TrackA.ContractionGlue
import census_bridge.triangulation.TrackA.CertData.ValidMaps
import Mathlib.Tactic

/-!
# Track A: Setup for the vertex-split inverse bridge

Provides:
1. `decodeTriang n w : Triangulation n`: conversion from packed catalog words to `Triangulation n`.
2. `exists_contractible_setup`: normalizes any `SimplicialSphere (m + 1) F` (`m ≥ 4`) via a vertex
   swap so that a contractible edge sits at `{v₀.castSucc, Fin.last m}`.
3. `liftPerm`: lifts `σ₀ : Equiv.Perm (Fin m)` to `Fin (m + 1)` fixing `Fin.last m`, commuting
   with `contractFaces` and preserving `ContractibleSetup`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset SplitCheck CertData

/-- Convert a `Nat` triple to a `Finset (Fin n)` (empty if out of bounds). -/
def tripleToFinset (n : ℕ) (t : Nat × Nat × Nat) : Finset (Fin n) :=
  if h : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n then
    {⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩, ⟨t.2.2, h.2.2⟩}
  else ∅

/-- Convert a list of `Nat` triples to a `Triangulation n`. -/
def listToTriang (n : ℕ) (fs : List (Nat × Nat × Nat)) : Triangulation n :=
  (fs.map (tripleToFinset n)).toFinset

/-- Decode a packed catalog word at level `n` into a `Triangulation n`. -/
def decodeTriang (n : ℕ) (w : Nat) : Triangulation n :=
  listToTriang n (decodeFaces (2 * n - 4) w)

/-- Normalize any `SimplicialSphere (m + 1) F` (`m ≥ 4`) by a vertex swap so that a
contractible edge sits at `{v₀.castSucc, Fin.last m}`. -/
theorem exists_contractible_setup {m : ℕ} (hm4 : 4 ≤ m) {F : Triangulation (m + 1)}
    (h : SimplicialSphere (m + 1) F) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (v₀ a₀ b₀ : Fin m),
      ContractibleSetup (relabel σ F) v₀ a₀ b₀ := by
  obtain ⟨v, d, hd, c, i, hcv, hlink, hcomm⟩ := exists_contractible_edge h
  let w := c i
  let a := c (prevFin (by omega) i)
  let b := c (nextFin (by omega) i)
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap w (Fin.last m)
  have hSphere' : SimplicialSphere (m + 1) (relabel σ F) := h.relabel σ
  have hw_eq : σ w = Fin.last m := Equiv.swap_apply_left w (Fin.last m)
  have hv_ne_w : v ≠ w := (hcv i).symm
  have ha_ne_w : a ≠ w := by
    intro h'; have := c.injective h'
    have hval := congrArg Fin.val this
    simp only [prevFin] at hval
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega)] at hval; omega
    · have h1 : (i.val + d - 1) % d = i.val - 1 := by
        have : i.val + d - 1 = (i.val - 1) + d := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hval; omega
  have hb_ne_w : b ≠ w := by
    intro h'; have := c.injective h'
    have hval := congrArg Fin.val this
    simp only [nextFin] at hval
    have hi := i.isLt
    by_cases hlast : i.val + 1 = d
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have ha_ne_b : a ≠ b := fun h' => nextFin_ne_prevFin hd i (c.injective h').symm
  have hσv_ne : σ v ≠ Fin.last m := by rw [← hw_eq]; exact σ.injective.ne hv_ne_w
  have hσa_ne : σ a ≠ Fin.last m := by rw [← hw_eq]; exact σ.injective.ne ha_ne_w
  have hσb_ne : σ b ≠ Fin.last m := by rw [← hw_eq]; exact σ.injective.ne hb_ne_w
  let v₀ : Fin m := ⟨(σ v).val, lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ v).isLt) (fun h' => hσv_ne (Fin.ext h'))⟩
  let a₀ : Fin m := ⟨(σ a).val, lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ a).isLt) (fun h' => hσa_ne (Fin.ext h'))⟩
  let b₀ : Fin m := ⟨(σ b).val, lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ b).isLt) (fun h' => hσb_ne (Fin.ext h'))⟩
  have hv0_eq : v₀.castSucc = σ v := Fin.ext rfl
  have ha0_eq : a₀.castSucc = σ a := Fin.ext rfl
  have hb0_eq : b₀.castSucc = σ b := Fin.ext rfl
  refine ⟨σ, v₀, a₀, b₀, hm4, hSphere', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact hcv (prevFin (by omega) i) (σ.injective (ha0_eq.symm.trans (by rw [← heq, hv0_eq])))
  · intro heq; exact hcv (nextFin (by omega) i) (σ.injective (hb0_eq.symm.trans (by rw [← heq, hv0_eq])))
  · intro heq; exact ha_ne_b (σ.injective (ha0_eq.symm.trans (by rw [heq, hb0_eq])))
  · -- `{v₀.castSucc, Fin.last m, a₀.castSucc} ∈ relabel σ F`
    have hfa0 : ({v, a, w} : Finset (Fin (m + 1))) ∈ F := by
      have h1 := linkFace_mem hd hlink (prevFin (by omega) i)
      simpa [linkFace, nextFin_prevFin, a, w] using h1
    refine Finset.mem_image.mpr ⟨{v, a, w}, hfa0, ?_⟩
    rw [hv0_eq, ha0_eq, ← hw_eq]
    ext x; simp; tauto
  · -- `{v₀.castSucc, Fin.last m, b₀.castSucc} ∈ relabel σ F`
    have hfb0 : ({v, w, b} : Finset (Fin (m + 1))) ∈ F :=
      linkFace_mem hd hlink i
    refine Finset.mem_image.mpr ⟨{v, w, b}, hfb0, ?_⟩
    rw [hv0_eq, hb0_eq, ← hw_eq]
    ext x; simp
  · -- Common neighbors of `σ v` and `σ w` in `relabel σ F` are `σ a` and `σ b`.
    intro u huv huw
    rw [hv0_eq, mem_linkVerts_iff_edge hSphere', edges_relabel] at huv
    rw [← hw_eq, mem_linkVerts_iff_edge hSphere', edges_relabel] at huw
    obtain ⟨e1, he1, he1_eq⟩ := Finset.mem_image.mp huv
    obtain ⟨e2, he2, he2_eq⟩ := Finset.mem_image.mp huw
    have h1_eq : e1 = {v, σ.symm u} := by
      apply image_injective_perm σ; dsimp only
      rw [he1_eq]; simp
    have h2_eq : e2 = {w, σ.symm u} := by
      apply image_injective_perm σ; dsimp only
      rw [he2_eq]; simp
    have hcm := hcomm (σ.symm u)
      ((mem_linkVerts_iff_edge h v (σ.symm u)).mpr (h1_eq ▸ he1))
      ((mem_linkVerts_iff_edge h w (σ.symm u)).mpr (h2_eq ▸ he2))
    rcases hcm with h' | h'
    · left; rw [ha0_eq]; simpa [a] using congrArg σ h'
    · right; rw [hb0_eq]; simpa [b] using congrArg σ h'

/-- Lift `σ₀ : Equiv.Perm (Fin m)` to `Equiv.Perm (Fin (m + 1))` fixing `Fin.last m`. -/
def liftPerm {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun x := if h : x.val < m then (σ₀ ⟨x.val, h⟩).castSucc else Fin.last m
  invFun x := if h : x.val < m then (σ₀.symm ⟨x.val, h⟩).castSucc else Fin.last m
  left_inv x := by
    cases x using Fin.lastCases with
    | last => simp
    | cast x' => simp [x'.isLt]
  right_inv x := by
    cases x using Fin.lastCases with
    | last => simp
    | cast x' => simp [x'.isLt]

@[simp] lemma liftPerm_castSucc {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) (x : Fin m) :
    liftPerm σ₀ x.castSucc = (σ₀ x).castSucc := by
  simp [liftPerm, x.isLt]

@[simp] lemma liftPerm_last {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) :
    liftPerm σ₀ (Fin.last m) = Fin.last m := by
  simp [liftPerm]

lemma contractMap_liftPerm {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) (v₀ : Fin m) (x : Fin (m + 1)) :
    contractMap (σ₀ v₀) (liftPerm σ₀ x) = σ₀ (contractMap v₀ x) := by
  cases x using Fin.lastCases with
  | last => simp
  | cast x' => simp

/-- `contractFaces` commutes with `liftPerm`. -/
theorem contractFaces_relabel_lift {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) (v₀ : Fin m)
    (F : Triangulation (m + 1)) :
    contractFaces (σ₀ v₀) (relabel (liftPerm σ₀) F) = relabel σ₀ (contractFaces v₀ F) := by
  ext f'
  simp only [contractFaces, relabel, mem_image, mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨f, hfF, rfl⟩, hnotvw⟩, rfl⟩
    have hnotvw' : ¬ (v₀.castSucc ∈ f ∧ Fin.last m ∈ f) := by
      rintro ⟨hv, hw⟩
      exact hnotvw ⟨Finset.mem_image.mpr ⟨v₀.castSucc, hv, liftPerm_castSucc σ₀ v₀⟩,
        Finset.mem_image.mpr ⟨Fin.last m, hw, liftPerm_last σ₀⟩⟩
    refine ⟨f.image (contractMap v₀), ⟨f, ⟨hfF, hnotvw'⟩, rfl⟩, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    congr 1; funext x; exact (contractMap_liftPerm σ₀ v₀ x).symm
  · rintro ⟨_, ⟨f, ⟨hfF, hnotvw⟩, rfl⟩, rfl⟩
    have hnotvw' : ¬ ((σ₀ v₀).castSucc ∈ f.image (liftPerm σ₀) ∧ Fin.last m ∈ f.image (liftPerm σ₀)) := by
      rintro ⟨hv, hw⟩
      obtain ⟨x, hxf, hxv⟩ := Finset.mem_image.mp hv
      obtain ⟨y, hyf, hyw⟩ := Finset.mem_image.mp hw
      have hx : x = v₀.castSucc := (liftPerm σ₀).injective (hxv.trans (liftPerm_castSucc σ₀ v₀).symm)
      have hy : y = Fin.last m := (liftPerm σ₀).injective (hyw.trans (liftPerm_last σ₀).symm)
      exact hnotvw ⟨hx ▸ hxf, hy ▸ hyf⟩
    refine ⟨f.image (liftPerm σ₀), ⟨⟨f, hfF, rfl⟩, hnotvw'⟩, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    congr 1; funext x; exact contractMap_liftPerm σ₀ v₀ x

/-- `ContractibleSetup` is preserved by `liftPerm σ₀`. -/
theorem ContractibleSetup.relabel_lift {m : ℕ} {F : Triangulation (m + 1)} {v₀ a₀ b₀ : Fin m}
    (S : ContractibleSetup F v₀ a₀ b₀) (σ₀ : Equiv.Perm (Fin m)) :
    ContractibleSetup (relabel (liftPerm σ₀) F) (σ₀ v₀) (σ₀ a₀) (σ₀ b₀) where
  hm4 := S.hm4
  hSphere := S.hSphere.relabel (liftPerm σ₀)
  hv_ne_a := σ₀.injective.ne S.hv_ne_a
  hv_ne_b := σ₀.injective.ne S.hv_ne_b
  ha_ne_b := σ₀.injective.ne S.ha_ne_b
  hfa := by
    refine Finset.mem_image.mpr ⟨{v₀.castSucc, Fin.last m, a₀.castSucc}, S.hfa, ?_⟩
    ext x; simp
  hfb := by
    refine Finset.mem_image.mpr ⟨{v₀.castSucc, Fin.last m, b₀.castSucc}, S.hfb, ?_⟩
    ext x; simp
  hcommon := by
    intro u huv huw
    have hSphere' := S.hSphere.relabel (liftPerm σ₀)
    rw [← liftPerm_castSucc σ₀ v₀, mem_linkVerts_iff_edge hSphere', edges_relabel] at huv
    rw [← liftPerm_last σ₀, mem_linkVerts_iff_edge hSphere', edges_relabel] at huw
    obtain ⟨e1, he1, he1_eq⟩ := Finset.mem_image.mp huv
    obtain ⟨e2, he2, he2_eq⟩ := Finset.mem_image.mp huw
    have h1_eq : e1 = {v₀.castSucc, (liftPerm σ₀).symm u} := by
      apply image_injective_perm (liftPerm σ₀); dsimp only; rw [he1_eq]; simp
    have h2_eq : e2 = {Fin.last m, (liftPerm σ₀).symm u} := by
      apply image_injective_perm (liftPerm σ₀); dsimp only; rw [he2_eq]; simp
    have hcm := S.hcommon ((liftPerm σ₀).symm u)
      ((mem_linkVerts_iff_edge S.hSphere v₀.castSucc _).mpr (h1_eq ▸ he1))
      ((mem_linkVerts_iff_edge S.hSphere (Fin.last m) _).mpr (h2_eq ▸ he2))
    rcases hcm with h' | h'
    · left; rw [← liftPerm_castSucc σ₀ a₀, ← h', Equiv.apply_symm_apply]
    · right; rw [← liftPerm_castSucc σ₀ b₀, ← h', Equiv.apply_symm_apply]

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.exists_contractible_setup
#print axioms Thomson.DelaunayHandoff.SphereTriang.contractFaces_relabel_lift
#print axioms Thomson.DelaunayHandoff.SphereTriang.ContractibleSetup.relabel_lift
