import census_bridge.triangulation.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# Combinatorial Jordan separation via `F₂`-homology (`H₁ = 0`)

For any `SimplicialSphere n F`, the Euler characteristic `V - E + F = 2` together with
edge-face incidence (= 2), single-cycle vertex links, and 1-skeleton connectivity forces
`range ∂₂ = ker ∂₁` over `ZMod 2`.

As an immediate corollary (~30 lines of link-cycle parity), no two crossing chords
`{c i₁, c i₃}` and `{c i₂, c i₄}` (`i₁ < i₂ < i₃ < i₄`) can simultaneously lie in
`edges F` for any vertex link cycle `c : Fin d ↪ Fin n`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang

open Finset

/-! ### 1. Link-cycle face helpers -/

/-- Next index modulo `d`. -/
def nextFin {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Previous index modulo `d`. -/
def prevFin {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd⟩

lemma nextFin_prevFin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    nextFin hd (prevFin hd i) = i := by
  ext
  simp only [nextFin, prevFin]
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [h0]; simp [Nat.sub_add_cancel hd]
  · have : (i.val + d - 1) % d = i.val - 1 := by
      have h1 : i.val + d - 1 = (i.val - 1) + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hi]

lemma prevFin_nextFin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    prevFin hd (nextFin hd i) = i := by
  ext
  simp only [nextFin, prevFin]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = d
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show i.val + 1 < d by omega)]
    have h1 : i.val + 1 + d - 1 = i.val + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma nextFin_ne_prevFin {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    nextFin (by omega) i ≠ prevFin (by omega) i := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [nextFin, prevFin] at hval
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hval
    simp [Nat.mod_eq_of_lt (show 1 < d by omega), Nat.mod_eq_of_lt (show d - 1 < d by omega)] at hval
    omega
  · by_cases hlast : i.val + 1 = d
    · rw [hlast, Nat.mod_self] at hval
      have h2 : (i.val + d - 1) % d = i.val - 1 := by
        have : i.val + d - 1 = (i.val - 1) + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval
      have h2 : (i.val + d - 1) % d = i.val - 1 := by
        have : i.val + d - 1 = (i.val - 1) + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval
      omega

/-- The `i`-th face around vertex `v` along its link cycle `c`. -/
def linkFace {n d : ℕ} (hd : 0 < d) (v : Fin n) (c : Fin d ↪ Fin n) (i : Fin d) :
    Finset (Fin n) :=
  {v, c i, c (nextFin hd i)}

lemma mem_F_of_linkEdges {n : ℕ} {F : Triangulation n} {v : Fin n} {e : Finset (Fin n)}
    (he : e ∈ linkEdges F v) : insert v e ∈ F ∧ v ∉ e := by
  simp only [linkEdges, mem_image, mem_filter] at he
  obtain ⟨f, ⟨hfF, hvf⟩, rfl⟩ := he
  exact ⟨by rwa [Finset.insert_erase hvf], Finset.notMem_erase v f⟩

lemma linkFace_mem {n d : ℕ} {F : Triangulation n} {v : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n}
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    (i : Fin d) :
    linkFace (by omega) v c i ∈ F := by
  have he : ({c i, c (nextFin (by omega) i)} : Finset (Fin n)) ∈ linkEdges F v := by
    rw [hlink]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact (mem_F_of_linkEdges he).1

lemma exists_linkFace_of_mem {n d : ℕ} {F : Triangulation n} {v : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n}
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    {f : Finset (Fin n)} (hf : f ∈ F) (hvf : v ∈ f) :
    ∃ i : Fin d, f = linkFace (by omega) v c i := by
  have he : f.erase v ∈ linkEdges F v := by
    simp only [linkEdges, mem_image, mem_filter]
    exact ⟨f, ⟨hf, hvf⟩, rfl⟩
  rw [hlink] at he
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
  refine ⟨i, ?_⟩
  have hins := Finset.insert_erase hvf
  rw [← hins, ← hi]
  rfl

lemma linkFace_prev_ne_curr {n d : ℕ} (hd : 3 ≤ d) (v : Fin n) (c : Fin d ↪ Fin n)
    (hcv : ∀ i : Fin d, c i ≠ v) (i : Fin d) :
    linkFace (by omega) v c (prevFin (by omega) i) ≠ linkFace (by omega) v c i := by
  intro heq
  have hmem : c (prevFin (by omega) i) ∈ linkFace (by omega) v c i := by
    rw [← heq]
    simp [linkFace]
  simp only [linkFace, mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h2 | h3
  · exact hcv _ h1
  · have hpi := c.injective h2
    have hval := congrArg Fin.val hpi
    simp only [prevFin] at hval
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0] at hval
      simp [Nat.mod_eq_of_lt (show d - 1 < d by omega)] at hval
      omega
    · have : (i.val + d - 1) % d = i.val - 1 := by
        have h1' : i.val + d - 1 = (i.val - 1) + d := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval
      omega
  · exact nextFin_ne_prevFin hd i (c.injective h3.symm)

lemma spoke_edge_mem {n d : ℕ} {F : Triangulation n} {v : Fin n} (hd : 3 ≤ d)
    {c : Fin d ↪ Fin n} (hcv : ∀ i : Fin d, c i ≠ v)
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    (i : Fin d) :
    ({v, c i} : Finset (Fin n)) ∈ edges F := by
  rw [mem_edges_iff]
  refine ⟨linkFace (by omega) v c i, linkFace_mem hd hlink i, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [linkFace]
  · rw [Finset.card_pair (hcv i).symm]

lemma incidentFaces_spoke {n d : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    {v : Fin n} (hd : 3 ≤ d) {c : Fin d ↪ Fin n} (hcv : ∀ i : Fin d, c i ≠ v)
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    (i : Fin d) :
    incidentFaces F {v, c i} =
      {linkFace (by omega) v c (prevFin (by omega) i), linkFace (by omega) v c i} := by
  have he : ({v, c i} : Finset (Fin n)) ∈ edges F := spoke_edge_mem hd hcv hlink i
  have hcard : (incidentFaces F {v, c i}).card = 2 := h.edge_two_faces _ he
  have hsub : {linkFace (by omega) v c (prevFin (by omega) i), linkFace (by omega) v c i} ⊆
      incidentFaces F {v, c i} := by
    intro f hf
    simp only [mem_insert, mem_singleton] at hf
    simp only [incidentFaces, mem_filter]
    rcases hf with rfl | rfl
    · refine ⟨linkFace_mem hd hlink _, ?_⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [linkFace]
      · simp [linkFace, nextFin_prevFin]
    · refine ⟨linkFace_mem hd hlink _, ?_⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [linkFace]
  have hpair : ({linkFace (by omega) v c (prevFin (by omega) i), linkFace (by omega) v c i} :
      Finset (Finset (Fin n))).card = 2 :=
    Finset.card_pair (linkFace_prev_ne_curr hd v c hcv i)
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-! ### 2. `F₂`-chain complex (`∂₂ : C₂ → C₁`, `∂₁ : C₁ → C₀`) -/

/-- Boundary map `∂₂ : (F → ZMod 2) → (edges F → ZMod 2)`. -/
def d2 {n : ℕ} (F : Triangulation n) : (F → ZMod 2) →ₗ[ZMod 2] (edges F → ZMod 2) where
  toFun z e := ∑ f : F, if e.val ⊆ f.val then z f else 0
  map_add' z₁ z₂ := by
    ext e
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  map_smul' a z := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp

/-- Boundary map `∂₁ : (edges F → ZMod 2) → (Fin n → ZMod 2)`. -/
def d1 {n : ℕ} (F : Triangulation n) : (edges F → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun c u := ∑ e : edges F, if u ∈ e.val then c e else 0
  map_add' c₁ c₂ := by
    ext u
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  map_smul' a c := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp

/-- Augmentation map `ε : (Fin n → ZMod 2) → ZMod 2`. -/
def aug (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ u : Fin n, x u
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- `∂₁ ∘ ∂₂ = 0`. -/
theorem d1_comp_d2 {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (z : F → ZMod 2) : d1 F (d2 F z) = 0 := by
  ext u
  simp only [d1, d2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hswap : (∑ e : edges F, if u ∈ e.val then ∑ f : F, if e.val ⊆ f.val then z f else 0 else (0 : ZMod 2)) =
      ∑ f : F, (∑ e : edges F, if u ∈ e.val ∧ e.val ⊆ f.val then z f else (0 : ZMod 2)) := by
    have hpush : ∀ e : edges F,
        (if u ∈ e.val then ∑ f : F, if e.val ⊆ f.val then z f else (0 : ZMod 2) else 0) =
        ∑ f : F, if u ∈ e.val ∧ e.val ⊆ f.val then z f else 0 := by
      intro e
      by_cases hue : u ∈ e.val
      · simp [hue]
      · simp [hue]
    rw [Finset.sum_congr rfl fun e _ => hpush e, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_eq_zero fun f _ => ?_
  by_cases huf : u ∈ f.val
  · -- `f.val` has card 3, so `f.val.erase u` has card 2, giving exactly 2 edges of `f` containing `u`.
    have hc2 : (f.val.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem huf, h.all_triangles f.val f.property]
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
    have hau : a ≠ u := by
      have ha : a ∈ f.val.erase u := by rw [hpair]; simp
      exact (Finset.mem_erase.mp ha).1
    have hbu : b ≠ u := by
      have hb : b ∈ f.val.erase u := by rw [hpair]; simp
      exact (Finset.mem_erase.mp hb).1
    have hea : ({u, a} : Finset (Fin n)) ∈ edges F := by
      rw [mem_edges_iff]
      refine ⟨f.val, f.property, ?_, Finset.card_pair hau.symm⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huf
      · exact Finset.mem_of_mem_erase (by rw [hpair]; simp)
    have heb : ({u, b} : Finset (Fin n)) ∈ edges F := by
      rw [mem_edges_iff]
      refine ⟨f.val, f.property, ?_, Finset.card_pair hbu.symm⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huf
      · exact Finset.mem_of_mem_erase (by rw [hpair]; simp)
    let ea : edges F := ⟨{u, a}, hea⟩
    let eb : edges F := ⟨{u, b}, heb⟩
    have heab : ea ≠ eb := by
      intro heq
      have h1 : a ∈ ({u, b} : Finset (Fin n)) := by
        have := congrArg Subtype.val heq
        change ({u, a} : Finset (Fin n)) = {u, b} at this
        rw [← this]; simp
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact hau h1
      · exact hab h1
    have hfilt : (Finset.univ.filter (fun e : edges F => u ∈ e.val ∧ e.val ⊆ f.val)) = {ea, eb} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hue, hsub⟩
        have hec : e.val.card = 2 := card_of_mem_edges e.property
        have h1 : (e.val.erase u).card = 1 := by
          rw [Finset.card_erase_of_mem hue, hec]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hwf : w ∈ f.val.erase u := by
          have hwe : w ∈ e.val.erase u := by rw [hw]; simp
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwe).1, hsub (Finset.mem_of_mem_erase hwe)⟩
        rw [hpair] at hwf
        simp only [mem_insert, mem_singleton] at hwf
        have he_eq : e.val = {u, w} := by
          rw [← Finset.insert_erase hue, hw]
        rcases hwf with rfl | rfl
        · left; exact Subtype.ext he_eq
        · right; exact Subtype.ext he_eq
      · rintro (rfl | rfl)
        · refine ⟨by simp [ea], ?_⟩
          intro x hx
          simp only [ea, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact huf
          · exact Finset.mem_of_mem_erase (by rw [hpair]; simp)
        · refine ⟨by simp [eb], ?_⟩
          intro x hx
          simp only [eb, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact huf
          · exact Finset.mem_of_mem_erase (by rw [hpair]; simp)
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair heab, zmod2_add_self]
  · refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with hcond
    · exfalso; exact huf (hcond.2 hcond.1)
    · rfl

/-- Evaluate `d2 F z` on a spoke edge `{v, c i}` as `z(prevFace) + z(currFace)`. -/
lemma d2_spoke_eq {n d : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    {v : Fin n} (hd : 3 ≤ d) {c : Fin d ↪ Fin n} (hcv : ∀ i : Fin d, c i ≠ v)
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    (z : F → ZMod 2) (i : Fin d) :
    d2 F z ⟨{v, c i}, spoke_edge_mem hd hcv hlink i⟩ =
      z ⟨linkFace (by omega) v c (prevFin (by omega) i), linkFace_mem hd hlink _⟩ +
      z ⟨linkFace (by omega) v c i, linkFace_mem hd hlink _⟩ := by
  simp only [d2, LinearMap.coe_mk, AddHom.coe_mk]
  let f1 : F := ⟨linkFace (by omega) v c (prevFin (by omega) i), linkFace_mem hd hlink _⟩
  let f2 : F := ⟨linkFace (by omega) v c i, linkFace_mem hd hlink _⟩
  have hne : f1 ≠ f2 := fun heq =>
    linkFace_prev_ne_curr hd v c hcv i (congrArg Subtype.val heq)
  have hfilt : Finset.univ.filter (fun f : F => ({v, c i} : Finset (Fin n)) ⊆ f.val) = {f1, f2} := by
    have hinc := incidentFaces_spoke h hd hcv hlink i
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hsub
      have hmem : f.val ∈ incidentFaces F {v, c i} := by
        simp [incidentFaces, f.property, hsub]
      rw [hinc] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · left; exact Subtype.ext h1
      · right; exact Subtype.ext h2
    · rintro (rfl | rfl)
      · have : f1.val ∈ incidentFaces F {v, c i} := by rw [hinc]; simp [f1]
        exact (Finset.mem_filter.mp this).2
      · have : f2.val ∈ incidentFaces F {v, c i} := by rw [hinc]; simp [f2]
        exact (Finset.mem_filter.mp this).2
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]

/-- If `d2 F z` vanishes on every spoke edge around `v`, then `z` is constant on all faces
containing `v`. -/
lemma const_around_vertex {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (z : F → ZMod 2) (v : Fin n)
    (hzero : ∀ e : edges F, v ∈ e.val → d2 F z e = 0)
    (f₁ f₂ : F) (hf₁ : v ∈ f₁.val) (hf₂ : v ∈ f₂.val) :
    z f₁ = z f₂ := by
  obtain ⟨d, hd, c, hcv, hlink⟩ := h.link_single_cycle v
  have hstep : ∀ k : ℕ, (hk : k < d) →
      z ⟨linkFace (by omega) v c ⟨k, hk⟩, linkFace_mem hd hlink _⟩ =
      z ⟨linkFace (by omega) v c ⟨0, by omega⟩, linkFace_mem hd hlink _⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hsp := hzero ⟨{v, c ⟨m + 1, hm⟩}, spoke_edge_mem hd hcv hlink ⟨m + 1, hm⟩⟩ (by simp)
      rw [d2_spoke_eq h hd hcv hlink z ⟨m + 1, hm⟩] at hsp
      have hprev : prevFin (by omega) ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
        ext
        simp only [prevFin]
        have h1 : m + 1 + d - 1 = m + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have heq := (zmod2_eq_of_add_eq_zero hsp).symm
      rw [← ih (by omega)]
      convert heq using 2
      exact Subtype.ext (congrArg (linkFace (by omega) v c) hprev.symm)
  obtain ⟨i₁, hi₁⟩ := exists_linkFace_of_mem hd hlink f₁.property hf₁
  obtain ⟨i₂, hi₂⟩ := exists_linkFace_of_mem hd hlink f₂.property hf₂
  have h1 : f₁ = ⟨linkFace (by omega) v c i₁, linkFace_mem hd hlink i₁⟩ := Subtype.ext hi₁
  have h2 : f₂ = ⟨linkFace (by omega) v c i₂, linkFace_mem hd hlink i₂⟩ := Subtype.ext hi₂
  rw [h1, h2, hstep i₁.val i₁.isLt, hstep i₂.val i₂.isLt]

lemma nonempty_faces {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (hn : 0 < n) : F.Nonempty := by
  obtain ⟨d, hd, c, _, hlink⟩ := h.link_single_cycle ⟨0, hn⟩
  exact ⟨linkFace (by omega) ⟨0, hn⟩ c ⟨0, by omega⟩, linkFace_mem hd hlink _⟩

/-- Every `z ∈ ker (d2 F)` is constant on `F`. -/
lemma ker_d2_const {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (z : F → ZMod 2) (hz : d2 F z = 0) (f₁ f₂ : F) : z f₁ = z f₂ := by
  have hzero : ∀ v (e : edges F), v ∈ e.val → d2 F z e = 0 := fun _ e _ => by
    rw [hz]; rfl
  have hcard1 : f₁.val.card = 3 := h.all_triangles f₁.val f₁.property
  have hcard2 : f₂.val.card = 3 := h.all_triangles f₂.val f₂.property
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < f₁.val.card)
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < f₂.val.card)
  -- Show that `z` takes the same value on all faces containing `u` as on all faces containing `w`
  -- whenever `ReflTransGen (adj F) u w`.
  have hwalk : ∀ u w : Fin n, Relation.ReflTransGen (adj F) u w →
      ∀ g₁ g₂ : F, u ∈ g₁.val → w ∈ g₂.val → z g₁ = z g₂ := by
    intro u w hpath
    induction hpath with
    | refl =>
      intro g₁ g₂ hg₁ hg₂
      exact const_around_vertex h z u (hzero u) g₁ g₂ hg₁ hg₂
    | @tail b c_v _ hstep ih =>
      intro g₁ g₂ hg₁ hg₂
      obtain ⟨fm, hfmF, hsub, _⟩ := mem_edges_iff.mp hstep
      have hbm : b ∈ fm := hsub (by simp)
      have hcm : c_v ∈ fm := hsub (by simp)
      exact (ih g₁ ⟨fm, hfmF⟩ hg₁ hbm).trans
        (const_around_vertex h z c_v (hzero c_v) ⟨fm, hfmF⟩ g₂ hcm hg₂)
  exact hwalk u₁ u₂ (h.connected u₁ u₂) f₁ f₂ hu₁ hu₂

lemma const_one_mem_ker_d2 {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F) :
    (fun _ : F => (1 : ZMod 2)) ∈ LinearMap.ker (d2 F) := by
  rw [LinearMap.mem_ker]
  ext e
  simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hfilt : (Finset.univ.filter (fun f : F => e.val ⊆ f.val)).card = 2 := by
    have hinc := h.edge_two_faces e.val e.property
    have heq : (Finset.univ.filter (fun f : F => e.val ⊆ f.val)).card =
        (incidentFaces F e.val).card := by
      refine Finset.card_bij (fun f _ => f.val) ?_ ?_ ?_
      · intro f hf
        simp only [mem_filter, mem_univ, true_and] at hf
        simp [incidentFaces, f.property, hf]
      · intro f₁ _ f₂ _ heq; exact Subtype.ext heq
      · intro f hf
        simp only [incidentFaces, mem_filter] at hf
        exact ⟨⟨f, hf.1⟩, by simp [hf.2], rfl⟩
    omega
  rw [← Finset.sum_filter, Finset.sum_const, hfilt]
  show (2 : ℕ) • (1 : ZMod 2) = 0
  decide

theorem finrank_ker_d2 {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (hn : 0 < n) : Module.finrank (ZMod 2) (LinearMap.ker (d2 F)) = 1 := by
  obtain ⟨f0, hf0⟩ := nonempty_faces h hn
  have hne : (fun _ : F => (1 : ZMod 2)) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨f0, hf0⟩
    simp at this
  have hspan : LinearMap.ker (d2 F) = Submodule.span (ZMod 2) {(fun _ : F => (1 : ZMod 2))} := by
    apply le_antisymm
    · intro z hz
      rw [Submodule.mem_span_singleton]
      refine ⟨z ⟨f0, hf0⟩, ?_⟩
      ext f
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact ker_d2_const h z (LinearMap.mem_ker.mp hz) ⟨f0, hf0⟩ f
    · rw [Submodule.span_singleton_le_iff_mem]
      exact const_one_mem_ker_d2 h
  rw [hspan, finrank_span_singleton hne]

/-- `range (d1 F) = ker (aug n)`. -/
theorem range_d1_eq_ker_aug {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (hn : 0 < n) : LinearMap.range (d1 F) = LinearMap.ker (aug n) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [aug, d1, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hc2 : e.val.card = 2 := card_of_mem_edges e.property
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc2
    have hfilt : Finset.univ.filter (fun u : Fin n => u ∈ e.val) = {a, b} := by
      ext u; simp [hpair]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hab, zmod2_add_self]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    let u0 : Fin n := ⟨0, hn⟩
    -- First show that `δ_{u0} + δ_v ∈ range (d1 F)` for every `v : Fin n` by path induction.
    have hpair_mem : ∀ v : Fin n,
        (fun w : Fin n => (if w = u0 then (1 : ZMod 2) else 0) + (if w = v then 1 else 0)) ∈
          LinearMap.range (d1 F) := by
      intro v
      have hpath := h.connected u0 v
      induction hpath with
      | refl =>
        refine ⟨0, ?_⟩
        ext w
        simp [zmod2_add_self]
      | @tail a b _ hstep ih =>
        have hed : ({a, b} : Finset (Fin n)) ∈ edges F := hstep
        have hab : a ≠ b := by
          have hc2 := card_of_mem_edges hed
          intro heq; subst heq; simp at hc2
        let e_ab : edges F := ⟨{a, b}, hed⟩
        have hstep_mem : (fun w : Fin n =>
            (if w = a then (1 : ZMod 2) else 0) + (if w = b then 1 else 0)) ∈
              LinearMap.range (d1 F) := by
          refine ⟨fun e => if e = e_ab then 1 else 0, ?_⟩
          ext w
          simp only [d1, LinearMap.coe_mk, AddHom.coe_mk]
          have hsum : (∑ e : edges F, if w ∈ e.val then (if e = e_ab then (1 : ZMod 2) else 0) else 0) =
              if w ∈ e_ab.val then (1 : ZMod 2) else 0 := by
            rw [Finset.sum_eq_single e_ab]
            · simp
            · intro e _ hne; simp [hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rw [hsum]
          change (if w ∈ ({a, b} : Finset (Fin n)) then (1 : ZMod 2) else 0) = _
          by_cases hwa : w = a
          · subst hwa; simp [hab]
          · by_cases hwb : w = b
            · subst hwb; simp [Ne.symm hab]
            · simp [hwa, hwb]
        have hsum_mem := Submodule.add_mem _ ih hstep_mem
        convert hsum_mem using 1
        ext w
        simp only [Pi.add_apply]
        by_cases hwa : w = a
        · subst hwa; simp only [ite_true]; ring_nf
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2, zero_add]
        · simp [hwa]
    -- Now express `x` as `∑ v : Fin n, x v • (δ_{u0} + δ_v)` using `∑ v, x v = 0`.
    have hx_eq : x = ∑ v : Fin n,
        x v • (fun w : Fin n => (if w = u0 then (1 : ZMod 2) else 0) + (if w = v then 1 else 0)) := by
      ext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have h1 : (∑ v : Fin n, x v * if w = u0 then (1 : ZMod 2) else 0) = 0 := by
        by_cases hw : w = u0
        · simp only [hw, ite_true, mul_one]
          exact hx
        · simp [hw]
      have h2 : (∑ v : Fin n, x v * if w = v then (1 : ZMod 2) else 0) = x w := by
        rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hvw; simp [Ne.symm hvw]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [h1, h2, zero_add]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hpair_mem v)

theorem finrank_range_d1 {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (hn : 0 < n) : Module.finrank (ZMod 2) (LinearMap.range (d1 F)) = n - 1 := by
  rw [range_d1_eq_ker_aug h hn]
  have hsurj : LinearMap.range (aug n) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    refine ⟨fun u => if u = ⟨0, hn⟩ then a else 0, ?_⟩
    simp [aug]
  have hrn := LinearMap.finrank_range_add_finrank_ker (aug n)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
  simp only [Fintype.card_fin] at hrn
  omega

/-- Key theorem (`H₁(F; F₂) = 0`): every `F₂` 1-cycle is the boundary of a 2-chain. -/
theorem range_d2_eq_ker_d1 {n : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    (hn : 0 < n) : LinearMap.range (d2 F) = LinearMap.ker (d1 F) := by
  have hle : LinearMap.range (d2 F) ≤ LinearMap.ker (d1 F) := by
    rintro _ ⟨z, rfl⟩
    exact LinearMap.mem_ker.mpr (d1_comp_d2 h z)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hr2 := LinearMap.finrank_range_add_finrank_ker (d2 F)
  have hr1 := LinearMap.finrank_range_add_finrank_ker (d1 F)
  rw [finrank_ker_d2 h hn] at hr2
  rw [finrank_range_d1 h hn] at hr1
  have hdim2 : Module.finrank (ZMod 2) (F → ZMod 2) = F.card := by simp
  have hdim1 : Module.finrank (ZMod 2) (edges F → ZMod 2) = (edges F).card := by simp
  rw [hdim2] at hr2
  rw [hdim1] at hr1
  have heu := h.euler
  omega

/-! ### 3. Crossing-chord obstruction on a vertex link cycle -/

/-- No two crossing chords `{c i₁, c i₃}` and `{c i₂, c i₄}` (`i₁ < i₂ < i₃ < i₄`) can both
belong to `edges F` for any vertex link cycle `c : Fin d ↪ Fin n` of a `SimplicialSphere n F`. -/
theorem no_crossing_chords {n d : ℕ} {F : Triangulation n} (h : SimplicialSphere n F)
    {v : Fin n} (hd : 3 ≤ d) {c : Fin d ↪ Fin n} (hcv : ∀ i : Fin d, c i ≠ v)
    (hlink : linkEdges F v = Finset.univ.image (fun i : Fin d =>
      ({c i, c (nextFin (by omega) i)} : Finset (Fin n))))
    {i₁ i₂ i₃ i₄ : Fin d}
    (h12 : i₁.val < i₂.val) (h23 : i₂.val < i₃.val) (h34 : i₃.val < i₄.val)
    (he1 : ({c i₁, c i₃} : Finset (Fin n)) ∈ edges F)
    (he2 : ({c i₂, c i₄} : Finset (Fin n)) ∈ edges F) : False := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  let e_v1 : edges F := ⟨{v, c i₁}, spoke_edge_mem hd hcv hlink i₁⟩
  let e_v3 : edges F := ⟨{v, c i₃}, spoke_edge_mem hd hcv hlink i₃⟩
  let e_13 : edges F := ⟨{c i₁, c i₃}, he1⟩
  have h13_ne : i₁ ≠ i₃ := fun heq => by omega
  have hc13_ne : c i₁ ≠ c i₃ := fun heq => h13_ne (c.injective heq)
  have hev1_v3 : e_v1 ≠ e_v3 := by
    intro heq
    have hm : c i₁ ∈ ({v, c i₃} : Finset (Fin n)) := by
      have := congrArg Subtype.val heq; change ({v, c i₁} : Finset (Fin n)) = {v, c i₃} at this
      rw [← this]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hcv i₁ h1
    · exact hc13_ne h2
  have hev1_13 : e_v1 ≠ e_13 := by
    intro heq
    have hm : v ∈ ({c i₁, c i₃} : Finset (Fin n)) := by
      have := congrArg Subtype.val heq; change ({v, c i₁} : Finset (Fin n)) = {c i₁, c i₃} at this
      rw [← this]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hcv i₁ h1.symm
    · exact hcv i₃ h2.symm
  have hev3_13 : e_v3 ≠ e_13 := by
    intro heq
    have hm : v ∈ ({c i₁, c i₃} : Finset (Fin n)) := by
      have := congrArg Subtype.val heq; change ({v, c i₃} : Finset (Fin n)) = {c i₁, c i₃} at this
      rw [← this]; simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h1 | h2
    · exact hcv i₁ h1.symm
    · exact hcv i₃ h2.symm
  -- Define the 3-cycle `γ = 1_{e_v1} + 1_{e_v3} + 1_{e_13}` and check `γ ∈ ker (d1 F)`.
  let γ : edges F → ZMod 2 := fun e =>
    if e = e_v1 ∨ e = e_v3 ∨ e = e_13 then 1 else 0
  have hγ_ker : γ ∈ LinearMap.ker (d1 F) := by
    rw [LinearMap.mem_ker]
    ext u
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hsum : (∑ e : edges F, if u ∈ e.val then γ e else 0) =
        (if u ∈ e_v1.val then (1 : ZMod 2) else 0) +
        (if u ∈ e_v3.val then 1 else 0) +
        (if u ∈ e_13.val then 1 else 0) := by
      have hfilt : (∑ e : edges F, if u ∈ e.val then γ e else 0) =
          ∑ e ∈ ({e_v1, e_v3, e_13} : Finset (edges F)), if u ∈ e.val then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun e he => ?_
          simp only [mem_insert, mem_singleton] at he
          simp [γ, he]
        · intro e _ hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          simp [γ, hnot.1, hnot.2.1, hnot.2.2]
      rw [hfilt, Finset.sum_insert (by simp [hev1_v3, hev1_13]),
        Finset.sum_pair hev3_13, add_assoc]
    rw [hsum]
    change (if u ∈ ({v, c i₁} : Finset (Fin n)) then (1 : ZMod 2) else 0) +
      (if u ∈ ({v, c i₃} : Finset (Fin n)) then 1 else 0) +
      (if u ∈ ({c i₁, c i₃} : Finset (Fin n)) then 1 else 0) = 0
    by_cases huv : u = v
    · subst huv; simp [Ne.symm (hcv i₁), Ne.symm (hcv i₃), zmod2_add_self]
    · by_cases hu1 : u = c i₁
      · subst hu1; simp [hcv i₁, hc13_ne, zmod2_add_self]
      · by_cases hu3 : u = c i₃
        · subst hu3; simp [hcv i₃, Ne.symm hc13_ne, zmod2_add_self]
        · simp [huv, hu1, hu3]
  -- By `H₁ = 0`, pick `z : F → ZMod 2` with `d2 F z = γ`.
  rw [← range_d2_eq_ker_d1 h hn] at hγ_ker
  obtain ⟨z, hz⟩ := hγ_ker
  -- Helper: evaluate `γ` on spoke `{v, c k}`.
  have hγ_spoke : ∀ k : Fin d,
      γ ⟨{v, c k}, spoke_edge_mem hd hcv hlink k⟩ = if k = i₁ ∨ k = i₃ then 1 else 0 := by
    intro k
    simp only [γ]
    have h_iff : (⟨{v, c k}, spoke_edge_mem hd hcv hlink k⟩ : edges F) = e_v1 ∨
        (⟨{v, c k}, spoke_edge_mem hd hcv hlink k⟩ : edges F) = e_v3 ∨
        (⟨{v, c k}, spoke_edge_mem hd hcv hlink k⟩ : edges F) = e_13 ↔ k = i₁ ∨ k = i₃ := by
      constructor
      · rintro (h1 | h2 | h3)
        · left
          have hm : c k ∈ ({v, c i₁} : Finset (Fin n)) := by
            have := congrArg Subtype.val h1; change ({v, c k} : Finset (Fin n)) = {v, c i₁} at this
            rw [← this]; simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h' | h'
          · exact (hcv k h').elim
          · exact c.injective h'
        · right
          have hm : c k ∈ ({v, c i₃} : Finset (Fin n)) := by
            have := congrArg Subtype.val h2; change ({v, c k} : Finset (Fin n)) = {v, c i₃} at this
            rw [← this]; simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h' | h'
          · exact (hcv k h').elim
          · exact c.injective h'
        · exfalso
          have hm : v ∈ ({c i₁, c i₃} : Finset (Fin n)) := by
            have := congrArg Subtype.val h3; change ({v, c k} : Finset (Fin n)) = {c i₁, c i₃} at this
            rw [← this]; simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h' | h'
          · exact hcv i₁ h'.symm
          · exact hcv i₃ h'.symm
      · rintro (rfl | rfl)
        · left; rfl
        · right; left; rfl
    by_cases hk : k = i₁ ∨ k = i₃
    · rw [if_pos hk, if_pos (h_iff.mpr hk)]
    · rw [if_neg hk, if_neg (fun h' => hk (h_iff.mp h'))]
  -- Walk along the link of `v` from `i₂` to `i₄`: crosses `i₃` once and never `i₁`!
  let lf (k : Fin d) : F := ⟨linkFace (by omega) v c k, linkFace_mem hd hlink k⟩
  have hstep_v : ∀ m : ℕ, (hm : m + 1 < d) →
      z (lf ⟨m, by omega⟩) + z (lf ⟨m + 1, hm⟩) =
        if (⟨m + 1, hm⟩ : Fin d) = i₁ ∨ (⟨m + 1, hm⟩ : Fin d) = i₃ then 1 else 0 := by
    intro m hm
    have hsp := congrFun hz ⟨{v, c ⟨m + 1, hm⟩}, spoke_edge_mem hd hcv hlink ⟨m + 1, hm⟩⟩
    rw [d2_spoke_eq h hd hcv hlink z ⟨m + 1, hm⟩, hγ_spoke ⟨m + 1, hm⟩] at hsp
    have hprev : prevFin (by omega) ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
      ext
      simp only [prevFin]
      have h1 : m + 1 + d - 1 = m + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlf_eq : (⟨linkFace (by omega) v c (prevFin (by omega) ⟨m + 1, hm⟩),
        linkFace_mem hd hlink _⟩ : F) = lf ⟨m, by omega⟩ :=
      Subtype.ext (congrArg (linkFace (by omega) v c) hprev)
    rw [hlf_eq] at hsp
    exact hsp
  -- For `i₂ ≤ k < i₃`: `z (lf k) = z (lf i₂)`.
  have h_before : ∀ k : ℕ, (hk : k < d) → i₂.val ≤ k → k < i₃.val →
      z (lf ⟨k, hk⟩) = z (lf i₂) := by
    intro k
    induction k with
    | zero => intro hk hge _; exfalso; omega
    | succ m ih =>
      intro hm hge hlt
      by_cases heq : m + 1 = i₂.val
      · have hfin : (⟨m + 1, hm⟩ : Fin d) = i₂ := Fin.ext heq
        rw [hfin]
      · have hs := hstep_v m hm
        have hne1 : (⟨m + 1, hm⟩ : Fin d) ≠ i₁ := fun h' => by
          have := congrArg Fin.val h'; simp at this; omega
        have hne3 : (⟨m + 1, hm⟩ : Fin d) ≠ i₃ := fun h' => by
          have := congrArg Fin.val h'; simp at this; omega
        simp only [hne1, hne3, or_self, ite_false] at hs
        exact (zmod2_eq_of_add_eq_zero hs).symm.trans (ih (by omega) (by omega) (by omega))
  -- Step across `i₃`: `z (lf i₃) = z (lf i₂) + 1`.
  have h_cross : z (lf i₃) = z (lf i₂) + 1 := by
    have hpos : 0 < i₃.val := by omega
    have hs := hstep_v (i₃.val - 1) (by omega)
    have hfin : (⟨i₃.val - 1 + 1, by omega⟩ : Fin d) = i₃ := Fin.ext (by simp; omega)
    rw [hfin] at hs
    simp only [or_true, ite_true] at hs
    have hprev := h_before (i₃.val - 1) (by omega) (by omega) (by omega)
    rw [hprev] at hs
    have h1 : z (lf i₂) + z (lf i₃) = 1 := hs
    generalize z (lf i₂) = a at h1 ⊢
    generalize z (lf i₃) = b at h1 ⊢
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)
  -- For `i₃ ≤ k ≤ i₄`: `z (lf k) = z (lf i₃)`.
  have h_after : ∀ k : ℕ, (hk : k < d) → i₃.val ≤ k → k ≤ i₄.val →
      z (lf ⟨k, hk⟩) = z (lf i₃) := by
    intro k
    induction k with
    | zero => intro hk hge _; exfalso; omega
    | succ m ih =>
      intro hm hge hle
      by_cases heq : m + 1 = i₃.val
      · have hfin : (⟨m + 1, hm⟩ : Fin d) = i₃ := Fin.ext heq
        rw [hfin]
      · have hs := hstep_v m hm
        have hne1 : (⟨m + 1, hm⟩ : Fin d) ≠ i₁ := fun h' => by
          have := congrArg Fin.val h'; simp at this; omega
        have hne3 : (⟨m + 1, hm⟩ : Fin d) ≠ i₃ := fun h' => by
          have := congrArg Fin.val h'; simp at this; omega
        simp only [hne1, hne3, or_self, ite_false] at hs
        exact (zmod2_eq_of_add_eq_zero hs).symm.trans (ih (by omega) (by omega) (by omega))
  have h_diff : z (lf i₄) = z (lf i₂) + 1 := by
    have ha := h_after i₄.val i₄.isLt (by omega) le_rfl
    have hfin : (⟨i₄.val, i₄.isLt⟩ : Fin d) = i₄ := rfl
    rw [hfin] at ha
    rw [ha, h_cross]
  -- Now pick any face `g ∈ F` containing the chord `{c i₂, c i₄}`.
  obtain ⟨gval, hgF, hg_sub, _⟩ := mem_edges_iff.mp he2
  let g : F := ⟨gval, hgF⟩
  have h2_in_g : c i₂ ∈ g.val := hg_sub (by simp)
  have h4_in_g : c i₄ ∈ g.val := hg_sub (by simp)
  -- `d2 F z` vanishes on every edge containing `c i₂` (since `c i₂ ∉ {v, c i₁, c i₃}`).
  have hz2 : ∀ e : edges F, c i₂ ∈ e.val → d2 F z e = 0 := by
    intro e he
    rw [congrFun hz e]
    simp only [γ]
    rw [if_neg]
    rintro (rfl | rfl | rfl)
    · simp only [e_v1, mem_insert, mem_singleton] at he
      rcases he with h1 | h2
      · exact hcv i₂ h1
      · have := c.injective h2; omega
    · simp only [e_v3, mem_insert, mem_singleton] at he
      rcases he with h1 | h2
      · exact hcv i₂ h1
      · have := c.injective h2; omega
    · simp only [e_13, mem_insert, mem_singleton] at he
      rcases he with h1 | h2
      · have := c.injective h1; omega
      · have := c.injective h2; omega
  -- `d2 F z` vanishes on every edge containing `c i₄` (since `c i₄ ∉ {v, c i₁, c i₃}`).
  have hz4 : ∀ e : edges F, c i₄ ∈ e.val → d2 F z e = 0 := by
    intro e he
    rw [congrFun hz e]
    simp only [γ]
    rw [if_neg]
    rintro (rfl | rfl | rfl)
    · simp only [e_v1, mem_insert, mem_singleton] at he
      rcases he with h1 | h2
      · exact hcv i₄ h1
      · have := c.injective h2; omega
    · simp only [e_v3, mem_insert, mem_singleton] at he
      rcases he with h1 | h2
      · exact hcv i₄ h1
      · have := c.injective h2; omega
    · simp only [e_13, mem_insert, mem_singleton] at he
      rcases he with h1 | h2
      · have := c.injective h1; omega
      · have := c.injective h2; omega
  have heq2 : z (lf i₂) = z g :=
    const_around_vertex h z (c i₂) hz2 (lf i₂) g (by simp [lf, linkFace]) h2_in_g
  have heq4 : z (lf i₄) = z g :=
    const_around_vertex h z (c i₄) hz4 (lf i₄) g (by simp [lf, linkFace]) h4_in_g
  have hcontra : z (lf i₂) = z (lf i₂) + 1 := by
    rw [← h_diff, heq4, ← heq2]
  have h01 : (0 : ZMod 2) = 1 := by
    have := congrArg (fun x => x + z (lf i₂)) hcontra
    simpa [add_comm, add_left_comm, zmod2_add_self] using this
  exact absurd h01 (by decide)

end Thomson.DelaunayHandoff.SphereTriang

#print axioms Thomson.DelaunayHandoff.SphereTriang.range_d2_eq_ker_d1
#print axioms Thomson.DelaunayHandoff.SphereTriang.no_crossing_chords
