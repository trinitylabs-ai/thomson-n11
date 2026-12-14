import CapCeil.Cap55Core

/-! # Empty 55° cap, part 1: samples, the moment vector, moment semantics (Claude, 2026-12-12)

A pole `y` and eleven sites `p i`. Chord types: `0` (group) the pole–site pairs `(y, p i)`, `1` the ordered
distinct site pairs `(p i, p j)` (marginals of type 0 in both slots, symmetric). Chord pseudo-types `2, 3`.
`momsem55`: every moment row of the scheme evaluates to its average (all sample dots `< 1`). -/

namespace Thomson.Cap55
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

structure PoleCfg where
  y : V3
  p : Fin 11 → V3

namespace PoleCfg
variable (c : PoleCfg)

def sA : List (V3 × V3) := (List.finRange 11).map (fun i => (c.y, c.p i))
def sP : List (V3 × V3) :=
  (List.finRange 11).flatMap (fun i => ((List.finRange 11).filter (fun j => j ≠ i)).map (fun j => (c.p i, c.p j)))
def samp (g : ℕ) : List (V3 × V3) := if g = 0 then c.sA else c.sP

theorem sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem sum_sA (F : V3 × V3 → ℝ) : (c.sA.map F).sum = ∑ i : Fin 11, F (c.y, c.p i) := by
  rw [sA, List.map_map, Fin.sum_univ_def]; rfl

theorem sum_sP (F : V3 × V3 → ℝ) :
    (c.sP.map F).sum = ∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then F (c.p i, c.p j) else 0 := by
  rw [sP, List.map_flatMap, sum_flatMap', Fin.sum_univ_def]
  congr 1; apply List.map_congr_left; intro i _
  rw [List.map_map, sum_filter_map, Fin.sum_univ_def]
  simp [Function.comp]

theorem len_sA : c.sA.length = 11 := by simp [sA]
theorem len_sP : c.sP.length = 110 := by
  have h : ∀ i : Fin 11, ((List.finRange 11).filter (fun j => j ≠ i)).length = 10 := by decide
  simp only [sP, List.length_flatMap, List.length_map, h]; rfl

theorem samp_ne_nil (g : ℕ) : c.samp g ≠ [] := by
  intro h
  have : (c.samp g).length = 0 := by rw [h]; rfl
  unfold samp at this; split_ifs at this
  · rw [len_sA] at this; omega
  · rw [len_sP] at this; omega

theorem avg_sA (F : V3 × V3 → ℝ) : avg c.sA F = (∑ i : Fin 11, F (c.y, c.p i)) / 11 := by
  unfold avg; rw [sum_sA, len_sA]; norm_num

theorem avg_sP (F : V3 × V3 → ℝ) :
    avg c.sP F = (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then F (c.p i, c.p j) else 0) / 110 := by
  unfold avg; rw [sum_sP, len_sP]; norm_num

theorem card_ne (i : Fin 11) : ∑ j : Fin 11, (if j ≠ i then (1 : ℝ) else 0) = 10 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.filter_ne' univ i, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  norm_num

theorem unif1 (f : ℝ → ℝ) : avg c.sP (fun q => f (dot3 c.y q.1)) = avg c.sA (fun q => f (dot3 q.1 q.2)) := by
  rw [avg_sP, avg_sA]
  have : ∀ i : Fin 11, (∑ j : Fin 11, if j ≠ i then f (dot3 c.y (c.p i)) else 0) = 10 * f (dot3 c.y (c.p i)) := by
    intro i; rw [← card_ne i, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  simp only [this, ← Finset.mul_sum]; ring

theorem unif2 (f : ℝ → ℝ) : avg c.sP (fun q => f (dot3 c.y q.2)) = avg c.sA (fun q => f (dot3 q.1 q.2)) := by
  rw [avg_sP, avg_sA, Finset.sum_comm]
  have : ∀ j : Fin 11, (∑ i : Fin 11, if j ≠ i then f (dot3 c.y (c.p j)) else 0) = 10 * f (dot3 c.y (c.p j)) := by
    intro j; rw [← card_ne j, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [this, ← Finset.mul_sum]; ring

theorem symP (F : V3 → V3 → ℝ) : avg c.sP (fun q => F q.1 q.2) = avg c.sP (fun q => F q.2 q.1) := by
  rw [avg_sP, avg_sP]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

end PoleCfg

def paL : List ℕ := [0, 0]
def pbL : List ℕ := [0, 0]

noncomputable def crdG (sc : Scheme) (c : PoleCfg) (g : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if g < 1 then (nx sc 0 (dot3 q.1 q.2), 0, 0)
  else (nx sc 0 (dot3 c.y q.1), nx sc 0 (dot3 c.y q.2), nx sc 1 (dot3 q.1 q.2))

noncomputable def Sx (c : PoleCfg) (st : ℕ) : List (V3 × V3) := c.samp (if st < 2 then st else st - 2)
noncomputable def Ox (st : ℕ) (q : V3 × V3) : ℝ := if st < 2 then 1 else 1 / chd q.1 q.2
noncomputable def Cx (sc : Scheme) (c : PoleCfg) (st : ℕ) (q : V3 × V3) : ℝ × ℝ × ℝ :=
  if st < 2 then crdG sc c st q else (sh sc (st - 2) q.1 q.2, 0, 0)

noncomputable def yv (sc : Scheme) (c : PoleCfg) (j : ℕ) : ℝ :=
  if j / sc.BLK < 2 then
    (if j % sc.BLK ≤ sc.A then
      (if j % sc.BLK = 1 then 0 else
        avg (c.samp (j / sc.BLK)) (fun q => cheb (j % sc.BLK) (sh sc (j / sc.BLK) q.1 q.2) / chd q.1 q.2))
     else avg (c.samp (j / sc.BLK)) (fun q => m3 (Thomson.StarInst7.dec sc.D (j % sc.BLK - (sc.A + 1)))
        (crdG sc c (j / sc.BLK) q).1 (crdG sc c (j / sc.BLK) q).2.1 (crdG sc c (j / sc.BLK) q).2.2))
  else 0

structure SC55 (sc : Scheme) : Prop where
  ng : sc.ng = 2
  isG : sc.isG = [true, false]
  pa : sc.pa = paL
  pb : sc.pb = pbL
  sy : sc.sy = [false, true]
  D : sc.D = 2 * sc.h + 1
  mA : sc.maxd ≤ sc.A
  pos : ∀ g < 2, (sc.cst g).2.1 ≠ 0 ∧ (sc.cst g).2.2.2 ≠ 0
  keys : ∀ g < 2, ∀ t ≤ sc.maxd, (nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)]
    (sc.tpair g t).1)).all (fun e => decide (e.1 ≤ sc.A)) = true

def Good (c : PoleCfg) : Prop := ∀ g < 2, ∀ q ∈ c.samp g, dot3 q.1 q.2 < 1

theorem ext_colT (sc : Scheme) (c : PoleCfg) (g a : ℕ) (hg : g < 2) (ha : a ≤ sc.A) :
    ext (yv sc c) (sc.colT g a) =
      if a = 1 then 0 else avg (c.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have haB : a < sc.BLK := by unfold Scheme.BLK; omega
  have e : sc.colT g a = (a + g * sc.BLK) + 1 := by unfold Scheme.colT; ring
  rw [e]
  show yv sc c (a + g * sc.BLK) = _
  have h1 : (a + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt haB, zero_add]
  have h2 : (a + g * sc.BLK) % sc.BLK = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haB]
  unfold yv
  rw [h1, h2, if_pos hg, if_pos ha]

theorem ext_colM (sc : Scheme) (c : PoleCfg) (g : ℕ) (k : K3) (hg : g < 2)
    (h1 : k.1 < sc.D) (h2 : k.2.1 < sc.D) (h3 : k.2.2 < sc.D) :
    ext (yv sc c) (sc.colM g k) =
      avg (c.samp g) (fun q => m3 k (crdG sc c g q).1 (crdG sc c g q).2.1 (crdG sc c g q).2.2) := by
  have hD : 0 < sc.D := by omega
  set idx := k.1 * sc.D * sc.D + k.2.1 * sc.D + k.2.2 with hidx
  have hidxlt : idx < sc.D ^ 3 := by
    have : k.2.1 * sc.D + k.2.2 < sc.D * sc.D := by nlinarith
    have : idx < (k.1 + 1) * (sc.D * sc.D) := by rw [hidx]; nlinarith
    calc idx < (k.1 + 1) * (sc.D * sc.D) := this
      _ ≤ sc.D * (sc.D * sc.D) := Nat.mul_le_mul_right _ (by omega)
      _ = sc.D ^ 3 := by ring
  have hB : 0 < sc.BLK := by unfold Scheme.BLK; omega
  have hrB : sc.A + 1 + idx < sc.BLK := by unfold Scheme.BLK; omega
  have e : sc.colM g k = ((sc.A + 1 + idx) + g * sc.BLK) + 1 := by unfold Scheme.colM; rw [hidx]; ring
  rw [e]
  show yv sc c ((sc.A + 1 + idx) + g * sc.BLK) = _
  have e1 : ((sc.A + 1 + idx) + g * sc.BLK) / sc.BLK = g := by
    rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
  have e2 : ((sc.A + 1 + idx) + g * sc.BLK) % sc.BLK = sc.A + 1 + idx := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrB]
  unfold yv
  rw [e1, e2, if_pos hg, if_neg (by omega), show sc.A + 1 + idx - (sc.A + 1) = idx by omega, hidx,
    Thomson.StarInst7.dec_enc sc.D k.1 k.2.1 k.2.2 h1 h2 h3]

theorem chordRow_val (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hs : Good c) (g a : ℕ) (hg : g < 2)
    (ha : a ≤ sc.A) :
    rval (sc.chordRow g a) (ext (yv sc c)) = avg (c.samp g) (fun q => cheb a (sh sc g q.1 q.2) / chd q.1 q.2) := by
  unfold Scheme.chordRow
  split_ifs with h1
  · subst h1
    rw [rval_nrmR]
    simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT sc c g 0 hg (by omega), if_neg (by norm_num)]
    have hw := (h.pos g hg).2
    have hx0 : ext (yv sc c) 0 = 1 := rfl
    rw [hx0]
    have hpt : ∀ q ∈ c.samp g, cheb 1 (sh sc g q.1 q.2) / chd q.1 q.2 =
        1 / (sc.cst g).2.2.2 + (-(sc.cst g).2.2.1 / (sc.cst g).2.2.2) * (cheb 0 (sh sc g q.1 q.2) / chd q.1 q.2) := by
      intro q hq
      have hd := (chd_pos q.1 q.2 (hs g hg q hq)).ne'
      have hw' : ((sc.cst g).2.2.2 : ℝ) ≠ 0 := by exact_mod_cast hw
      rw [cheb_one, cheb_zero, sh]; field_simp; ring
    rw [avg_congr _ _ _ hpt, avg_add, avg_mul, Thomson.StarInst7.avg_const _ (c.samp_ne_nil g)]
    push_cast; ring
  · simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ext_colT sc c g a hg ha, if_neg h1]; push_cast; ring

theorem group_val (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hs : Good c) (g t : ℕ) (hg : g < 2)
    (ht : t ≤ sc.maxd) :
    rval (sc.unimomRow g t) (ext (yv sc c)) = avg (c.samp g) (fun q => cheb t (nx sc g (dot3 q.1 q.2))) := by
  by_cases h0 : t = 0
  · subst h0
    simp only [Scheme.unimomRow, if_true, rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show ext (yv sc c) 0 = 1 from rfl]
    simp only [cheb_zero]
    rw [Thomson.StarInst7.avg_const _ (c.samp_ne_nil g)]; push_cast; ring
  · exact unimom_val sc g t h0 _ (c.samp g) (h.pos g hg).1 (h.pos g hg).2
      (fun a ha => chordRow_val sc h c hs g a hg ha) (h.keys g hg t ht) (hs g hg)

theorem momsem55 (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hs : Good c) :
    MomSem (Sx c) Ox (Cx sc c) sc.mom sc.supp (ext (yv sc c)) := by
  intro st k hk
  obtain ⟨k1, k2, k3⟩ := k
  unfold Scheme.supp at hk
  unfold Scheme.mom
  rw [h.ng] at hk ⊢
  by_cases h4 : 2 * 2 ≤ st
  · simp [h4] at hk
  rw [if_neg h4] at hk
  by_cases h2' : 2 ≤ st
  · rw [if_pos h2'] at hk ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
    subst hk2; subst hk3
    have hg : st - 2 < 2 := by omega
    rw [chordRow_val sc h c hs (st - 2) k1 hg hk1]
    simp only [Sx, Ox, Cx, if_neg (show ¬ st < 2 by omega)]
    apply avg_congr; intro q _
    simp only [m3, cheb_zero]; ring
  · rw [if_neg h2'] at hk ⊢
    have hst : st < 2 := by omega
    simp only [Sx, Ox, Cx, if_pos hst]
    by_cases hG : st < 1
    · have hst0 : st = 0 := by omega
      subst hst0
      have hig : sc.isG.getD 0 false = true := by rw [h.isG]; rfl
      rw [if_pos hig] at hk ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      obtain ⟨⟨hk2, hk3⟩, hk1⟩ := hk
      subst hk2; subst hk3
      rw [group_val sc h c hs 0 k1 hst hk1]
      apply avg_congr; intro q _
      simp only [crdG, if_pos hG, m3, cheb_zero]; ring
    · have hst1 : st = 1 := by omega
      subst hst1
      have hig : sc.isG.getD 1 false = false := by rw [h.isG]; rfl
      rw [if_neg (by rw [hig]; decide)] at hk ⊢
      have hcr : ∀ q : V3 × V3, crdG sc c 1 q = (nx sc 0 (dot3 c.y q.1), nx sc 0 (dot3 c.y q.2), nx sc 1 (dot3 q.1 q.2)) := by
        intro q; simp only [crdG, if_neg hG]
      simp only [hcr]
      have hS1 : c.samp 1 = c.sP := rfl
      have hS0 : c.samp 0 = c.sA := rfl
      simp only at hk ⊢
      by_cases c1 : k1 + k2 = 0
      · rw [if_pos c1] at hk ⊢
        obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k2 = 0 := by omega
        rw [group_val sc h c hs 1 k3 hst (by simpa using hk)]
        apply avg_congr; intro q _
        simp only [m3, cheb_zero]; ring
      · rw [if_neg c1] at hk ⊢
        by_cases c2 : k2 + k3 = 0
        · rw [if_pos c2] at hk ⊢
          obtain ⟨rfl, rfl⟩ : k2 = 0 ∧ k3 = 0 := by omega
          rw [h.pa, show paL.getD 1 0 = 0 from rfl, group_val sc h c hs 0 k1 (by norm_num) (by simpa using hk), hS1, hS0,
            ← c.unif1 (fun t => cheb k1 (nx sc 0 t))]
          apply avg_congr; intro q _
          simp only [m3, cheb_zero]; ring
        · rw [if_neg c2] at hk ⊢
          by_cases c3 : k1 + k3 = 0
          · rw [if_pos c3] at hk ⊢
            obtain ⟨rfl, rfl⟩ : k1 = 0 ∧ k3 = 0 := by omega
            rw [h.pb, show pbL.getD 1 0 = 0 from rfl, group_val sc h c hs 0 k2 (by norm_num) (by simpa using hk), hS1, hS0,
              ← c.unif2 (fun t => cheb k2 (nx sc 0 t))]
            apply avg_congr; intro q _
            simp only [m3, cheb_zero]; ring
          · rw [if_neg c3] at hk ⊢
            have hdeg : k1 + k2 + k3 ≤ 2 * sc.h := by simpa using hk
            have hD := h.D
            simp only [rval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            push_cast; rw [one_mul]
            split_ifs with hsw
            · rw [ext_colM sc c 1 _ hst (by simp; omega) (by simp; omega) (by simp; omega)]
              simp only [hcr, hS1]
              rw [c.symP (fun a b => m3 (k2, k1, k3) (nx sc 0 (dot3 c.y a)) (nx sc 0 (dot3 c.y b)) (nx sc 1 (dot3 a b)))]
              apply avg_congr; intro q _
              rw [Thomson.StarInst7.dot3_comm q.2 q.1, one_mul]
              exact Thomson.StarInst7.m3_swap (k1, k2, k3) _ _ _
            · rw [ext_colM sc c 1 _ hst (by simp; omega) (by simp; omega) (by simp; omega)]
              simp only [hcr]
              apply avg_congr; intro q _; ring

end Thomson.Cap55
