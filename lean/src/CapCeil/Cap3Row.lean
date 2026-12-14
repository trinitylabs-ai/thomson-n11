import CapCeil.Cap3Force
import CapCeil.Cap3Cos
import CapCeil.Cap55Win

/-! # Generic Covering-Radius Window Row Wrapper for `(3, 8)` `Cap3` Bounds (`Cap3Row`)

100% pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axiom`).
Turns a `(3, 8)` marked-cap bound `mainW` (universal or stationary) + outward cosine bounds
for `[rlo, rhi]` into a `CoveringRadius.Rows` implication on `Configuration 11`.
-/

namespace Thomson.Cap3
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.StarInst (V3 dot3 chd)

def triD_cs (U : UVT) : CS3 :=
  linN [(3, one3), (-1, mulN U.u U.u), (-1, mulN U.v U.v), (-1, mulN U.t U.t),
        (-2, U.u), (-2, U.v), (-2, U.t),
        (2, mulN U.u U.v), (2, mulN U.u U.t), (2, mulN U.v U.t)]

theorem ev3_circ_lo (sc : Scheme) (SL : ℚ) (w : ℕ) (W : List CS3)
    (hw : W.getD w [] = linN [(1, (uvt sc 2 2 2).det), (-(SL ^ 2), triD_cs (uvt sc 2 2 2))])
    (x y z : ℝ) :
    ev3 (W.getD w []) x y z =
      det3 (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z) -
      (SL : ℝ) ^ 2 * triD (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z) := by
  rw [hw]; dsimp only [triD_cs, det3, triD]
  simp only [ev3_linN, ev3_mulN, ev3_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ev3_det (uvt sc 2 2 2) x y z _ _ _ rfl rfl rfl]
  push_cast; ring

theorem ev3_circ_hi (sc : Scheme) (SH : ℚ) (w : ℕ) (W : List CS3)
    (hw : W.getD w [] = linN [(-1, (uvt sc 2 2 2).det), (SH ^ 2, triD_cs (uvt sc 2 2 2))])
    (x y z : ℝ) :
    ev3 (W.getD w []) x y z =
      -det3 (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z) +
      (SH : ℝ) ^ 2 * triD (ev3 (uvt sc 2 2 2).u x y z) (ev3 (uvt sc 2 2 2).v x y z) (ev3 (uvt sc 2 2 2).t x y z) := by
  rw [hw]; dsimp only [triD_cs, det3, triD]
  simp only [ev3_linN, ev3_mulN, ev3_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ev3_det (uvt sc 2 2 2) x y z _ _ _ rfl rfl rfl]
  push_cast; ring

theorem ev3_bary (sc : Scheme) (w : ℕ) (W : List CS3)
    (hw : W.getD w [] = linN [(1, one3), (1, (uvt sc 2 2 2).t), (-1, (uvt sc 2 2 2).u), (-1, (uvt sc 2 2 2).v)])
    (x y z : ℝ) :
    ev3 (W.getD w []) x y z =
      1 + ev3 (uvt sc 2 2 2).t x y z - ev3 (uvt sc 2 2 2).u x y z - ev3 (uvt sc 2 2 2).v x y z := by
  rw [hw]; simp only [ev3_linN, ev3_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

theorem ev3_cossum (sc : Scheme) (w : ℕ) (W : List CS3)
    (hw : W.getD w [] = linN [(4, mulN (uvt sc 0 0 2).u (uvt sc 0 0 2).u), (-1, one3), (-3, (uvt sc 0 0 2).t)])
    (x y z : ℝ) :
    ev3 (W.getD w []) x y z =
      4 * ev3 (uvt sc 0 0 2).u x y z ^ 2 - 1 - 3 * ev3 (uvt sc 0 0 2).t x y z := by
  rw [hw]; simp only [ev3_linN, ev3_mulN, ev3_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

theorem ev3_out3 (sc : Scheme) (w : ℕ) (W : List CS3)
    (hw : W.getD w [] = linN [(1, (uvt sc 0 1 3).u), (-1, (uvt sc 0 1 3).v)])
    (x y z : ℝ) :
    ev3 (W.getD w []) x y z = ev3 (uvt sc 0 1 3).u x y z - ev3 (uvt sc 0 1 3).v x y z := by
  rw [hw]; simp only [ev3_linN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

theorem of_all_getD (L : List Bool) (h : L.all id = true) (i : ℕ) (hi : i < L.length) :
    L.getD i false = true := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.all_eq_true.mp h L[i] (List.getElem_mem hi)

def parseIntsAux : List Char → Bool → Bool → ℕ → List ℤ → List ℤ
  | [], false, _, _, acc => acc.reverse
  | [], true, neg, cur, acc =>
      let v : ℤ := if neg then -(cur : ℤ) else (cur : ℤ)
      (v :: acc).reverse
  | c :: cs, inNum, neg, cur, acc =>
      if c = '-' then parseIntsAux cs true true 0 acc
      else if decide ('0' ≤ c ∧ c ≤ '9') then
        parseIntsAux cs true neg (cur * 10 + (c.toNat - '0'.toNat)) acc
      else if inNum then
        let v : ℤ := if neg then -(cur : ℤ) else (cur : ℤ)
        parseIntsAux cs false false 0 (v :: acc)
      else parseIntsAux cs false false 0 acc

def parseInts (s : String) : List ℤ := parseIntsAux s.toList false false 0 []

def unflattenL : ℕ → ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | 0, _, _, acc => acc.reverse
  | rem + 1, n, xs, acc =>
      let i := n - (rem + 1)
      let row := xs.take (i + 1) ++ List.replicate (n - (i + 1)) (0 : ℤ)
      unflattenL rem n (xs.drop (i + 1)) (row :: acc)

def parseL (n : ℕ) (s : String) : List (List ℤ) :=
  unflattenL n n (parseInts s) []

def decodeTerms : ℕ → List ℤ → List (K3 × ℚ) → (List (K3 × ℚ) × List ℤ)
  | 0, xs, acc => (acc.reverse, xs)
  | m + 1, k1 :: k2 :: k3 :: num :: den :: rest, acc =>
      decodeTerms m rest (((k1.toNat, k2.toNat, k3.toNat), mkRat num den.toNat) :: acc)
  | _, xs, acc => (acc.reverse, xs)

def decodeW : ℕ → List ℤ → List CS3 → List CS3
  | 0, _, acc => acc.reverse
  | nw + 1, cnt :: rest, acc =>
      let (p, rest') := decodeTerms cnt.toNat rest []
      decodeW nw rest' (p :: acc)
  | _, _, acc => acc.reverse

def parseW (nw : ℕ) (s : String) : List CS3 :=
  decodeW nw (parseInts s) []

theorem ev3_lat3 (a b : ℚ) (w : ℕ) (W : List CS3)
    (hw : W.getD w [] = mulN (linN [(1, one3), (a, [((1, 0, 0), 1)])]) (linN [(1, one3), (b, [((0, 1, 0), 1)])]))
    (x y z : ℝ) :
    ev3 (W.getD w []) x y z = (1 + (a : ℝ) * x) * (1 + (b : ℝ) * y) := by
  rw [hw]
  simp only [ev3_mulN, ev3_linN, ev3_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [ev3, m3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cheb_zero, cheb_one]
  push_cast; ring

theorem pts3_of_cfg (y : V3) (q : Thomson.Configuration 11) :
    pts3 ⟨y, fun a => q (Fin.castAdd 8 a), fun m => q (Fin.natAdd 3 m)⟩ = q := by
  ext i k
  unfold pts3
  split_ifs with h
  · rfl
  · dsimp; congr 1; ext; simp; omega

theorem sum_chd_perm (p : Thomson.Configuration 11) (σ : Equiv.Perm (Fin 11)) :
    (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (p (σ i)) (p (σ j)) else 0) / 2 =
      (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (p i) (p j) else 0) / 2 := by
  congr 1
  have h1 : (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (p (σ i)) (p (σ j)) else 0) =
      ∑ i : Fin 11, ∑ j : Fin 11, if σ j ≠ σ i then 1 / chd (p (σ i)) (p (σ j)) else 0 := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases hji : j ≠ i
    · rw [if_pos hji, if_pos (fun h => hji (σ.injective h))]
    · rw [if_neg hji, if_neg (fun h => hji (fun e => h (congrArg σ e)))]
  rw [h1]
  have hinner : ∀ i : Fin 11,
      (∑ j : Fin 11, if σ j ≠ σ i then 1 / chd (p (σ i)) (p (σ j)) else 0) =
        ∑ j : Fin 11, if j ≠ σ i then 1 / chd (p (σ i)) (p j) else 0 :=
    fun i => Equiv.sum_comp σ (fun j => if j ≠ σ i then 1 / chd (p (σ i)) (p j) else 0)
  simp only [hinner]
  exact Equiv.sum_comp σ (fun i => ∑ j : Fin 11, if j ≠ i then 1 / chd (p i) (p j) else 0)

/-- Universal (non-stationary) window row wrapper (`w6..w3`). -/
theorem row_of_main3 (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p)
    (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (rlo rhi SL SH claim margin : ℚ)
    (hrlo0 : (0 : ℝ) ≤ rlo) (hrhi90 : (rhi : ℝ) ≤ 90)
    (hSL0 : (0 : ℝ) < SL)
    (hcos_lo : (SL : ℝ) ≤ Real.cos ((rhi : ℝ) * Real.pi / 180))
    (hcos_hi : Real.cos ((rlo : ℝ) * Real.pi / 180) ≤ (SH : ℝ))
    (hclaim : (margin : ℝ) ≤ (claim : ℝ) - (40596450508190617 / 1000000000000000 : ℝ))
    (hmain : ∀ (c : Cfg3) (s : ℝ) (lam : Fin 3 → ℝ),
      dot3 c.y c.y = 1 →
      (∀ a, dot3 (c.b a) (c.b a) = 1) →
      (∀ m, dot3 (c.o m) (c.o m) = 1) →
      (∀ a, dot3 c.y (c.b a) = s) →
      (SL : ℝ) ≤ s → s ≤ (SH : ℝ) →
      (∀ m, dot3 c.y (c.o m) ≤ s) →
      (∀ a a', a' ≠ a → dot3 (c.b a) (c.b a') ≤ (283449 / 500000 : ℝ)) →
      (∀ a m, dot3 (c.b a) (c.o m) ≤ (283449 / 500000 : ℝ)) →
      (∀ m m', m' ≠ m → dot3 (c.o m) (c.o m') ≤ (283449 / 500000 : ℝ)) →
      (∀ a, 0 ≤ lam a) → (∑ a : Fin 3, lam a = 1) →
      (∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k) →
      (claim : ℝ) ≤
        (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then 1 / chd (c.b a) (c.b a') else 0) / 2 +
        (∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (c.b a) (c.o m)) +
        (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then 1 / chd (c.o m) (c.o m') else 0) / 2)
    (h1 : (rlo : ℝ) ≤ r) (h2 : r ≤ (rhi : ℝ)) :
    (margin : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have hpi := Real.pi_pos
  have hcl : Real.cos ((rhi : ℝ) * Real.pi / 180) ≤ Real.cos (r * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hch : Real.cos (r * Real.pi / 180) ≤ Real.cos ((rlo : ℝ) * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hs1 : (SL : ℝ) ≤ Real.cos (r * Real.pi / 180) := le_trans hcos_lo hcl
  have hs2 : Real.cos (r * Real.pi / 180) ≤ (SH : ℝ) := le_trans hch hcos_hi
  have hs_pos : 0 < Real.cos (r * Real.pi / 180) := lt_of_lt_of_le hSL0 hs1
  obtain ⟨y, σ, lam, hy, hall, hact, hlam0, hlam1, hcomb⟩ := exists_active_perm p hs hr hs_pos
  have hu : ∀ i : Fin 11, dot3 (p i) (p i) = 1 := by
    intro i; have := hs i; simp only [dot3, Fin.sum_univ_three] at this ⊢; nlinarith [this]
  have hdc : ∀ i j : Fin 11, i ≠ j → dot3 (p i) (p j) ≤ (283449 / 500000 : ℝ) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hM i j h
    · have := hM j i h; rw [Thomson.dot_comm] at this; exact this
  let q : Thomson.Configuration 11 := p ∘ σ
  let cfg : Cfg3 := ⟨y, fun a => q (Fin.castAdd 8 a), fun m => q (Fin.natAdd 3 m)⟩
  have hno : ∀ (a : Fin 3) (m : Fin 8), Fin.castAdd 8 a ≠ Fin.natAdd 3 m := fun a m h => by
    have := congrArg Fin.val h; simp [Fin.castAdd, Fin.natAdd] at this; omega
  have hB := hmain cfg (Real.cos (r * Real.pi / 180)) lam hy
    (fun a => hu _) (fun m => hu _) hact hs1 hs2 (fun m => hall _)
    (fun a a' hne => hdc _ _ (fun h => hne (Fin.castAdd_inj.mp (σ.injective h)).symm))
    (fun a m => hdc _ _ (fun h => hno a m (σ.injective h)))
    (fun m m' hne => hdc _ _ (fun h => hne ((Fin.natAdd_inj 3).mp (σ.injective h)).symm))
    hlam0 hlam1 hcomb
  have hsp := energy_split3 q
  dsimp only at hsp
  have hU : Thomson.DelaunayHandoff.comparisonU = 40596450508190617 / 1000000000000000 := by
    unfold Thomson.DelaunayHandoff.comparisonU; norm_num
  rw [hU, Thomson.Cap55.energy_eq p hs, ← sum_chd_perm p σ]
  change (margin : ℝ) ≤ (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (q i) (q j) else 0) / 2 -
    40596450508190617 / 1000000000000000
  rw [hsp]
  dsimp only [cfg] at hB
  linarith only [hB, hclaim]

/-- Stationary window row wrapper (`w2..w0`). -/
theorem row_of_main3_stat (p : Thomson.Configuration 11) (r : ℝ)
    (hs : Thomson.OnUnitSphere p)
    (hr : Thomson.CoveringRadius.HasRadius p r)
    (hM : ∀ i j : Fin 11, i < j → Thomson.dot (p i) (p j) ≤ (283449 / 500000 : ℝ))
    (rlo rhi SL SH claim margin : ℚ)
    (hrlo0 : (0 : ℝ) ≤ rlo) (hrhi90 : (rhi : ℝ) ≤ 90)
    (hSL0 : (0 : ℝ) < SL)
    (hcos_lo : (SL : ℝ) ≤ Real.cos ((rhi : ℝ) * Real.pi / 180))
    (hcos_hi : Real.cos ((rlo : ℝ) * Real.pi / 180) ≤ (SH : ℝ))
    (hclaim : (margin : ℝ) ≤ (claim : ℝ) - (40596450508190617 / 1000000000000000 : ℝ))
    (hmain : ∀ (c : Cfg3) (s : ℝ) (lam : Fin 3 → ℝ),
      Thomson.Stationary (pts3 c) →
      dot3 c.y c.y = 1 →
      (∀ a, dot3 (c.b a) (c.b a) = 1) →
      (∀ m, dot3 (c.o m) (c.o m) = 1) →
      (∀ a, dot3 c.y (c.b a) = s) →
      (SL : ℝ) ≤ s → s ≤ (SH : ℝ) →
      (∀ m, dot3 c.y (c.o m) ≤ s) →
      (∀ a a', a' ≠ a → dot3 (c.b a) (c.b a') ≤ (283449 / 500000 : ℝ)) →
      (∀ a m, dot3 (c.b a) (c.o m) ≤ (283449 / 500000 : ℝ)) →
      (∀ m m', m' ≠ m → dot3 (c.o m) (c.o m') ≤ (283449 / 500000 : ℝ)) →
      (∀ a, 0 ≤ lam a) → (∑ a : Fin 3, lam a = 1) →
      (∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k) →
      (claim : ℝ) ≤
        (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then 1 / chd (c.b a) (c.b a') else 0) / 2 +
        (∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (c.b a) (c.o m)) +
        (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then 1 / chd (c.o m) (c.o m') else 0) / 2)
    (hst : Thomson.Stationary p)
    (h1 : (rlo : ℝ) ≤ r) (h2 : r ≤ (rhi : ℝ)) :
    (margin : ℝ) ≤ Thomson.energy p - Thomson.DelaunayHandoff.comparisonU := by
  have hpi := Real.pi_pos
  have hcl : Real.cos ((rhi : ℝ) * Real.pi / 180) ≤ Real.cos (r * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hch : Real.cos (r * Real.pi / 180) ≤ Real.cos ((rlo : ℝ) * Real.pi / 180) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hs1 : (SL : ℝ) ≤ Real.cos (r * Real.pi / 180) := le_trans hcos_lo hcl
  have hs2 : Real.cos (r * Real.pi / 180) ≤ (SH : ℝ) := le_trans hch hcos_hi
  have hs_pos : 0 < Real.cos (r * Real.pi / 180) := lt_of_lt_of_le hSL0 hs1
  obtain ⟨y, σ, lam, hy, hall, hact, hlam0, hlam1, hcomb⟩ := exists_active_perm p hs hr hs_pos
  have hu : ∀ i : Fin 11, dot3 (p i) (p i) = 1 := by
    intro i; have := hs i; simp only [dot3, Fin.sum_univ_three] at this ⊢; nlinarith [this]
  have hdc : ∀ i j : Fin 11, i ≠ j → dot3 (p i) (p j) ≤ (283449 / 500000 : ℝ) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hM i j h
    · have := hM j i h; rw [Thomson.dot_comm] at this; exact this
  let q : Thomson.Configuration 11 := p ∘ σ
  let cfg : Cfg3 := ⟨y, fun a => q (Fin.castAdd 8 a), fun m => q (Fin.natAdd 3 m)⟩
  have hst_cfg : Thomson.Stationary (pts3 cfg) := by
    dsimp only [cfg]; rw [pts3_of_cfg y q]; exact stationary_reindex σ hst
  have hno : ∀ (a : Fin 3) (m : Fin 8), Fin.castAdd 8 a ≠ Fin.natAdd 3 m := fun a m h => by
    have := congrArg Fin.val h; simp [Fin.castAdd, Fin.natAdd] at this; omega
  have hB := hmain cfg (Real.cos (r * Real.pi / 180)) lam hst_cfg hy
    (fun a => hu _) (fun m => hu _) hact hs1 hs2 (fun m => hall _)
    (fun a a' hne => hdc _ _ (fun h => hne (Fin.castAdd_inj.mp (σ.injective h)).symm))
    (fun a m => hdc _ _ (fun h => hno a m (σ.injective h)))
    (fun m m' hne => hdc _ _ (fun h => hne ((Fin.natAdd_inj 3).mp (σ.injective h)).symm))
    hlam0 hlam1 hcomb
  have hsp := energy_split3 q
  dsimp only at hsp
  have hU : Thomson.DelaunayHandoff.comparisonU = 40596450508190617 / 1000000000000000 := by
    unfold Thomson.DelaunayHandoff.comparisonU; norm_num
  rw [hU, Thomson.Cap55.energy_eq p hs, ← sum_chd_perm p σ]
  change (margin : ℝ) ≤ (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (q i) (q j) else 0) / 2 -
    40596450508190617 / 1000000000000000
  rw [hsp]
  dsimp only [cfg] at hB
  linarith only [hB, hclaim]

end Thomson.Cap3
