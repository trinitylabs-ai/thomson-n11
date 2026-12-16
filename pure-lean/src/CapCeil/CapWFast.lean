import CapCeil.CapFast

/-! # Pure-Kernel Scaled-`ℤ` Polynomial Verifier `checkWSpecsZ` (`0` `Rat.mul`/`Rat.add`/`Nat.gcd`)

Verifies all `wchk_i` Chebyshev polynomial identities (`powN`, `UVT.q`, `legS`, `UVT.det`, `tou3`,
`dirPoly`, `linN`, `mulN`) in pure GMP `ℤ` arithmetic with `O(N log N)` balanced sparse merges,
then lifts linear-functional agreement `∀ f, lsumQ f p = lsumQ f (nrm3 q)` to exact syntactic
equality `p = nrm3 q` via strict `lt3`-sorted canonical uniqueness (`canon_cs3_eq_of_lsumQ`).
-/

namespace Thomson.CapFast
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3

/-! ## 1. Strict Total Order Properties of `lt3` & Canonical `CS3` Uniqueness -/

theorem lt3_irrefl (a : K3) : lt3 a a = false := by
  obtain ⟨a1, a2, a3⟩ := a
  simp [lt3]

theorem lt3_ne {a b : K3} (h : lt3 a b = true) : a ≠ b := by
  intro heq; subst heq; rw [lt3_irrefl] at h; cases h

theorem lt3_trans {a b c : K3} (hab : lt3 a b = true) (hbc : lt3 b c = true) : lt3 a c = true := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  simp only [lt3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem lt3_total (a b : K3) : lt3 a b = true ∨ a = b ∨ lt3 b a = true := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [lt3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  omega

def CanonCS3 (p : CS3) : Prop :=
  (p.map Prod.fst).Pairwise (fun a b => lt3 a b = true) ∧ ∀ e ∈ p, e.2 ≠ 0

theorem insG_lt3_sorted (c : K3) (v : ℚ) : ∀ {l : CS3},
    (l.map Prod.fst).Pairwise (fun a b => lt3 a b = true) →
    ((insG lt3 c v l).map Prod.fst).Pairwise (fun a b => lt3 a b = true)
  | [], _ => by simp [insG]
  | (c', v') :: rest, hl => by
      simp only [List.map_cons, List.pairwise_cons] at hl
      obtain ⟨hall, hrest⟩ := hl
      simp only [insG]
      by_cases h1 : c = c'
      · subst h1; simp only [↓reduceIte, List.map_cons, List.pairwise_cons]; exact ⟨hall, hrest⟩
      · rw [if_neg h1]
        by_cases h2 : lt3 c c' = true
        · rw [if_pos h2]
          simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
          refine ⟨?_, hall, hrest⟩
          intro x hx; rcases hx with rfl | hx'
          · exact h2
          · exact lt3_trans h2 (hall x hx')
        · rw [if_neg h2]
          have hgt : lt3 c' c = true := by
            rcases lt3_total c c' with hlt | heq | hgt
            · exact absurd hlt h2
            · exact absurd heq h1
            · exact hgt
          simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, insG_lt3_sorted c v hrest⟩
          intro x hx
          rcases (mem_insG_fst lt3 c v rest x).mp hx with rfl | hx'
          · exact hgt
          · exact hall x hx'

theorem mergeG_lt3_sorted : ∀ (a : CS3) {b : CS3},
    (b.map Prod.fst).Pairwise (fun x y => lt3 x y = true) →
    ((mergeG lt3 a b).map Prod.fst).Pairwise (fun x y => lt3 x y = true)
  | [], _, hb => hb
  | e :: a, _, hb => insG_lt3_sorted e.1 e.2 (mergeG_lt3_sorted a hb)

theorem normG_lt3_sorted : ∀ (d : ℕ) (r : CS3),
    ((normG lt3 d r).map Prod.fst).Pairwise (fun x y => lt3 x y = true)
  | 0, r => mergeG_lt3_sorted r List.Pairwise.nil
  | d + 1, r => by
      simp only [normG]
      split_ifs
      · exact mergeG_lt3_sorted r List.Pairwise.nil
      · exact mergeG_lt3_sorted _ (normG_lt3_sorted d _)

theorem nzG_lt3_sorted : ∀ {l : CS3},
    (l.map Prod.fst).Pairwise (fun x y => lt3 x y = true) →
    ((nzG l).map Prod.fst).Pairwise (fun x y => lt3 x y = true)
  | [], _ => List.Pairwise.nil
  | e :: rest, hl => by
      have ih := @nzG_lt3_sorted rest
      simp only [List.map_cons, List.pairwise_cons] at hl
      unfold nzG at ih ⊢
      rw [List.filter_cons]
      split_ifs with h0
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih hl.2⟩
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hl.1 y.1 (List.mem_map_of_mem (List.mem_of_mem_filter hy))
      · exact ih hl.2

theorem nrm3_canon (r : CS3) : CanonCS3 (nrm3 r) := by
  refine ⟨nzG_lt3_sorted (normG_lt3_sorted 12 r), ?_⟩
  intro e he
  unfold nrm3 nzG at he
  have hf := (List.mem_filter.mp he).2
  simpa [bne_iff_ne] using hf

def isCanonCS3Aux : K3 → CS3 → Bool
  | _, [] => true
  | prev, (k, q) :: rest => lt3 prev k && (q != 0) && isCanonCS3Aux k rest

def isCanonCS3 : CS3 → Bool
  | [] => true
  | (k, q) :: rest => (q != 0) && isCanonCS3Aux k rest

theorem isCanonCS3Aux_sound : ∀ (prev : K3) (l : CS3),
    isCanonCS3Aux prev l = true →
    (∀ x ∈ l.map Prod.fst, lt3 prev x = true) ∧
    (l.map Prod.fst).Pairwise (fun a b => lt3 a b = true) ∧
    (∀ e ∈ l, e.2 ≠ 0)
  | _, [], _ => ⟨by simp, List.Pairwise.nil, by simp⟩
  | prev, (k, q) :: rest, h => by
      simp only [isCanonCS3Aux, Bool.and_eq_true, bne_iff_ne] at h
      obtain ⟨⟨hlt, hq⟩, hrest⟩ := h
      obtain ⟨hprev_k, hpw, hnz⟩ := isCanonCS3Aux_sound k rest hrest
      refine ⟨?_, List.pairwise_cons.mpr ⟨hprev_k, hpw⟩, ?_⟩
      · intro x hx
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hlt
        · exact lt3_trans hlt (hprev_k x hx')
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact hq
        · exact hnz e he'

theorem isCanonCS3_sound {p : CS3} (h : isCanonCS3 p = true) : CanonCS3 p := by
  cases p with
  | nil => exact ⟨List.Pairwise.nil, by simp⟩
  | cons e rest =>
      obtain ⟨k, q⟩ := e
      simp only [isCanonCS3, Bool.and_eq_true, bne_iff_ne] at h
      obtain ⟨hq, hrest⟩ := h
      obtain ⟨hprev, hpw, hnz⟩ := isCanonCS3Aux_sound k rest hrest
      refine ⟨List.pairwise_cons.mpr ⟨hprev, hpw⟩, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hq
      · exact hnz x hx'

theorem lsumQ_ind_zero : ∀ {p : CS3} {k : K3},
    (∀ x ∈ p.map Prod.fst, x ≠ k) →
    lsumQ (fun x => if x = k then (1 : ℚ) else 0) p = 0
  | [], _, _ => rfl
  | (x, v) :: rest, k, hne => by
      rw [lsumQ_cons]
      have hx : x ≠ k := hne x (by simp)
      rw [if_neg hx, mul_zero, zero_add]
      exact lsumQ_ind_zero (fun y hy => hne y (List.mem_cons_of_mem _ hy))

theorem lsumQ_mask_head (k : K3) (g : K3 → ℚ) : ∀ {p : CS3},
    (∀ x ∈ p.map Prod.fst, x ≠ k) →
    lsumQ (fun x => if x = k then 0 else g x) p = lsumQ g p
  | [], _ => rfl
  | (x, v) :: rest, hne => by
      rw [lsumQ_cons, lsumQ_cons]
      have hx : x ≠ k := hne x (by simp)
      rw [if_neg hx, lsumQ_mask_head k g (fun y hy => hne y (List.mem_cons_of_mem _ hy))]

theorem canon_cs3_eq_of_lsumQ : ∀ {p q : CS3},
    CanonCS3 p → CanonCS3 q → (∀ f : K3 → ℚ, lsumQ f p = lsumQ f q) → p = q
  | [], [], _, _, _ => rfl
  | (ka, va) :: as, [], hp, _, h => by
      obtain ⟨hpw, hnz⟩ := hp
      simp only [List.map_cons, List.pairwise_cons] at hpw
      have hev := h (fun x => if x = ka then 1 else 0)
      rw [lsumQ_cons, if_pos rfl, mul_one,
          lsumQ_ind_zero (fun x hx => (lt3_ne (hpw.1 x hx)).symm), add_zero, lsumQ_nil] at hev
      exact absurd hev (hnz (ka, va) (by simp))
  | [], (kb, vb) :: bs, _, hq, h => by
      obtain ⟨hpw, hnz⟩ := hq
      simp only [List.map_cons, List.pairwise_cons] at hpw
      have hev := h (fun x => if x = kb then 1 else 0)
      rw [lsumQ_nil, lsumQ_cons, if_pos rfl, mul_one,
          lsumQ_ind_zero (fun x hx => (lt3_ne (hpw.1 x hx)).symm), add_zero] at hev
      exact absurd hev.symm (hnz (kb, vb) (by simp))
  | (ka, va) :: as, (kb, vb) :: bs, hp, hq, h => by
      obtain ⟨hpwA, hnzA⟩ := hp
      obtain ⟨hpwB, hnzB⟩ := hq
      simp only [List.map_cons, List.pairwise_cons] at hpwA hpwB
      rcases lt3_total ka kb with hlt | heq | hgt
      · have hev := h (fun x => if x = ka then 1 else 0)
        have hneB : ∀ x ∈ ((kb, vb) :: bs).map Prod.fst, x ≠ ka := by
          intro x hx
          simp only [List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact (lt3_ne hlt).symm
          · exact (lt3_ne (lt3_trans hlt (hpwB.1 x hx'))).symm
        rw [lsumQ_cons, if_pos rfl, mul_one,
            lsumQ_ind_zero (fun x hx => (lt3_ne (hpwA.1 x hx)).symm), add_zero,
            lsumQ_ind_zero hneB] at hev
        exact absurd hev (hnzA (ka, va) (by simp))
      · subst heq
        have hva : va = vb := by
          have hev := h (fun x => if x = ka then 1 else 0)
          rw [lsumQ_cons, lsumQ_cons, if_pos rfl, mul_one,
              lsumQ_ind_zero (fun x hx => (lt3_ne (hpwA.1 x hx)).symm),
              lsumQ_ind_zero (fun x hx => (lt3_ne (hpwB.1 x hx)).symm),
              add_zero, add_zero] at hev
          simpa using hev
        subst hva
        congr 1
        refine canon_cs3_eq_of_lsumQ
          ⟨hpwA.2, fun e he => hnzA e (List.mem_cons_of_mem _ he)⟩
          ⟨hpwB.2, fun e he => hnzB e (List.mem_cons_of_mem _ he)⟩
          (fun g => ?_)
        have hev := h (fun x => if x = ka then 0 else g x)
        rw [lsumQ_cons, lsumQ_cons, if_pos rfl, mul_zero, zero_add, zero_add,
            lsumQ_mask_head ka g (fun x hx => (lt3_ne (hpwA.1 x hx)).symm),
            lsumQ_mask_head ka g (fun x hx => (lt3_ne (hpwB.1 x hx)).symm)] at hev
        exact hev
      · have hev := h (fun x => if x = kb then 1 else 0)
        have hneA : ∀ x ∈ ((ka, va) :: as).map Prod.fst, x ≠ kb := by
          intro x hx
          simp only [List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact (lt3_ne hgt).symm
          · exact (lt3_ne (lt3_trans hgt (hpwA.1 x hx'))).symm
        rw [lsumQ_ind_zero hneA, lsumQ_cons, if_pos rfl, mul_one,
            lsumQ_ind_zero (fun x hx => (lt3_ne (hpwB.1 x hx)).symm), add_zero] at hev
        exact absurd hev.symm (hnzB (kb, vb) (by simp))

/-! ## 2. Scaled-`ℤ` Polynomial AST `PExpr` & Verifier `checkWSpecsZ` -/

def scaleCS3ZAux (mul : ℤ) : CS3Z → CS3Z → CS3Z
  | [], acc => acc.reverse
  | (k, v) :: rest, acc =>
      withStrictInt (mul * v) fun mv =>
        if mv == 0 then scaleCS3ZAux mul rest acc
        else scaleCS3ZAux mul rest ((k, mv) :: acc)

def scaleCS3Z (mul : ℤ) (pz : CS3Z) : CS3Z :=
  if mul == 0 then [] else scaleCS3ZAux mul pz []

theorem lsum3Z_scaleCS3ZAux (f : K3 → ℚ) (mul : ℤ) : ∀ (pz acc : CS3Z),
    lsum3Z f (scaleCS3ZAux mul pz acc) = lsum3Z f acc + (mul : ℚ) * lsum3Z f pz
  | [], acc => by
      change lsum3Z f (List.reverseAux acc []) = _
      rw [lsum3Z_reverseAux]; simp [lsum3Z]
  | (k, v) :: rest, acc => by
      simp only [scaleCS3ZAux, withStrictInt_eq]
      split_ifs with h0
      · have hmv : mul * v = 0 := beq_iff_eq.mp h0
        have hmvQ : (mul : ℚ) * (v : ℚ) = 0 := by exact_mod_cast hmv
        rw [lsum3Z_scaleCS3ZAux f mul rest acc]
        simp only [lsum3Z, List.map_cons, List.sum_cons]
        linear_combination -(hmvQ * f k)
      · rw [lsum3Z_scaleCS3ZAux f mul rest ((k, mul * v) :: acc)]
        simp only [lsum3Z, List.map_cons, List.sum_cons, Int.cast_mul]; ring

theorem lsum3Z_scaleCS3Z (f : K3 → ℚ) (mul : ℤ) (pz : CS3Z) :
    lsum3Z f (scaleCS3Z mul pz) = (mul : ℚ) * lsum3Z f pz := by
  unfold scaleCS3Z
  split_ifs with h0
  · have hm : mul = 0 := beq_iff_eq.mp h0
    subst hm; simp [lsum3Z]
  · rw [lsum3Z_scaleCS3ZAux]; simp [lsum3Z]

theorem lsumQ_sc3 (w : ℚ) (f : K3 → ℚ) : ∀ c : CS3,
    lsumQ f (Thomson.Sem.sc3 w c) = w * lsumQ f c
  | [] => by simp [Thomson.Sem.sc3, lsumQ]
  | (k, v) :: rest => by
      have ih := lsumQ_sc3 w f rest
      unfold Thomson.Sem.sc3 at ih ⊢
      simp only [List.map_cons, lsumQ_cons, ih]; ring

inductive PExpr where
  | raw (S : ℤ) (c : CS3)
  | wref (idx : ℕ)
  | nrm (a : PExpr)
  | mul (a b : PExpr)
  | linNil
  | linCons (Sq : ℤ) (q : ℚ) (e rest : PExpr)

def PExpr.toCS3 (getW : ℕ → CS3) : PExpr → CS3
  | .raw _ c => c
  | .wref i => getW i
  | .nrm a => nrm3 (a.toCS3 getW)
  | .mul a b => mul3 (a.toCS3 getW) (b.toCS3 getW)
  | .linNil => []
  | .linCons _ q e rest => Thomson.Sem.sc3 q (e.toCS3 getW) ++ rest.toCS3 getW

theorem buildWTreeZ_none :
    ∀ (ws : List CS3) (ss : List ℤ) (idx : ℕ) (wt : ITree CS3Z) (st : ITree ℤ) (wtOut : ITree CS3Z) (stOut : ITree ℤ),
    (∀ i, idx ≤ i → wt.getOpt i = none) →
    buildWTreeZ ws ss idx wt st = some (wtOut, stOut) →
    ∀ i, idx + ws.length ≤ i → wtOut.getOpt i = none
  | [], _, idx, wt, st, wtOut, stOut, hnone, h => by
      simp only [buildWTreeZ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simpa using hnone
  | _ :: _, [], _, _, _, _, _, _, h => by simp [buildWTreeZ] at h
  | p :: ps, s :: ss, idx, wt, st, wtOut, stOut, hnone, h => by
      simp only [buildWTreeZ] at h
      split_ifs at h with hspos
      cases hsc : scaleCS3 s p with
      | none => simp [hsc] at h
      | some pz =>
          rw [hsc] at h; dsimp only at h; rw [ITree.setStrict_eq, ITree.setStrict_eq] at h
          have hnone' : ∀ i, idx + 1 ≤ i → (wt.set idx pz).getOpt i = none := by
            intro i hi
            rw [ITree.getOpt_set, if_neg (by omega)]
            exact hnone i (by omega)
          have hrec := buildWTreeZ_none ps ss (idx + 1) (wt.set idx pz) (st.set idx s) wtOut stOut hnone' h
          intro i hi
          exact hrec i (by simp only [List.length_cons] at hi; omega)

def evalPExprZ (wt : ITree CS3Z) (st : ITree ℤ) : PExpr → Option (CS3Z × ℤ)
  | .raw S c =>
      if decide (0 < S) then
        match scaleCS3 S c with
        | some cz => some (cz, S)
        | none => none
      else none
  | .wref i =>
      match wt.getOpt i, st.getOpt i with
      | some pz, some s => some (pz, s)
      | _, _ => none
  | .nrm a => evalPExprZ wt st a
  | .mul a b =>
      match evalPExprZ wt st a, evalPExprZ wt st b with
      | some (az, Sa), some (bz, Sb) =>
          withStrictInt (8 * Sa * Sb) fun S => some (mul3Z az bz, S)
      | _, _ => none
  | .linNil => some ([], 1)
  | .linCons Sq q e rest =>
      if decide (0 < Sq) then
        match scaleQ Sq q, evalPExprZ wt st e, evalPExprZ wt st rest with
        | some mq, some (ez, Se), some (rz, Sr) =>
            withStrictInt (Sr * mq) fun m1 =>
              withStrictInt (Sq * Se) fun m2 =>
                withStrictInt (m2 * Sr) fun S =>
                  some (merge3Z (scaleCS3Z m1 ez) (scaleCS3Z m2 rz), S)
        | _, _, _ => none
      else none

theorem evalPExprZ_sound {W : List CS3} {wt : ITree CS3Z} {st : ITree ℤ}
    (hnone : ∀ i, W.length ≤ i → wt.getOpt i = none)
    (hinv : ∀ i < W.length, ∃ pz s, wt.getOpt i = some pz ∧ st.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ)) :
    ∀ (e : PExpr) (ez : CS3Z) (Se : ℤ),
    evalPExprZ wt st e = some (ez, Se) →
    0 < Se ∧ ∀ f : K3 → ℚ, lsum3Z f ez = lsumQ f (e.toCS3 (fun i => W.getD i [])) * (Se : ℚ)
  | .raw S c, ez, Se, h => by
      simp only [evalPExprZ] at h
      split_ifs at h with hS
      rw [decide_eq_true_eq] at hS
      cases hsc : scaleCS3 S c with
      | none => simp [hsc] at h
      | some cz =>
          rw [hsc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hS, fun f => scaleCS3_sound hsc f⟩
  | .wref i, ez, Se, h => by
      simp only [evalPExprZ] at h
      have hi : i < W.length := by
        by_contra hge
        rw [hnone i (by omega)] at h
        simp at h
      obtain ⟨pz, s, hwt, hst, hspos, hsum⟩ := hinv i hi
      rw [hwt, hst] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hspos, hsum⟩
  | .nrm a, ez, Se, h => by
      simp only [evalPExprZ] at h
      obtain ⟨hpos, hsum⟩ := evalPExprZ_sound hnone hinv a ez Se h
      refine ⟨hpos, fun f => ?_⟩
      dsimp only [PExpr.toCS3]
      rw [lsumQ_nrm3]
      exact hsum f
  | .mul a b, ez, Se, h => by
      simp only [evalPExprZ] at h
      cases ha : evalPExprZ wt st a with
      | none => simp [ha] at h
      | some pa =>
        obtain ⟨az, Sa⟩ := pa
        cases hb : evalPExprZ wt st b with
        | none => simp [ha, hb] at h
        | some pb =>
          obtain ⟨bz, Sb⟩ := pb
          rw [ha, hb] at h; simp only [withStrictInt_eq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hSa, hsumA⟩ := evalPExprZ_sound hnone hinv a az Sa ha
          obtain ⟨hSb, hsumB⟩ := evalPExprZ_sound hnone hinv b bz Sb hb
          refine ⟨by positivity, fun f => ?_⟩
          dsimp only [PExpr.toCS3]
          exact mul3Z_sound hsumA hsumB f
  | .linNil, ez, Se, h => by
      simp only [evalPExprZ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, fun _ => by simp [lsum3Z, PExpr.toCS3, lsumQ]⟩
  | .linCons Sq q e rest, ez, Se, h => by
      simp only [evalPExprZ] at h
      split_ifs at h with hSq
      rw [decide_eq_true_eq] at hSq
      cases hq : scaleQ Sq q with
      | none => simp [hq] at h
      | some mq =>
        cases he : evalPExprZ wt st e with
        | none => simp [hq, he] at h
        | some pe =>
          obtain ⟨ez0, Se0⟩ := pe
          cases hr : evalPExprZ wt st rest with
          | none => simp [hq, he, hr] at h
          | some pr =>
            obtain ⟨rz0, Sr0⟩ := pr
            rw [hq, he, hr] at h
            simp only [withStrictInt_eq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hSe, hsumE⟩ := evalPExprZ_sound hnone hinv e ez0 Se0 he
            obtain ⟨hSr, hsumR⟩ := evalPExprZ_sound hnone hinv rest rz0 Sr0 hr
            have hmq : (mq : ℚ) = q * (Sq : ℚ) := scaleQ_sound hq
            refine ⟨by positivity, fun f => ?_⟩
            dsimp only [PExpr.toCS3]
            rw [lsum3Z_merge3Z, lsum3Z_scaleCS3Z, lsum3Z_scaleCS3Z,
                hsumE f, hsumR f, lsumQ_append, lsumQ_sc3]
            push_cast
            rw [hmq]
            ring

inductive WSpecZ where
  | plain (rhs : CS3)
  | nrmExpr (e : PExpr)

def evalWSpecZ (getW : ℕ → CS3) : WSpecZ → CS3
  | .plain rhs => rhs
  | .nrmExpr e => nrm3 (e.toCS3 getW)

def checkWSpecsZAux (wt : ITree CS3Z) (st : ITree ℤ) : List CS3 → List WSpecZ → ℕ → Bool
  | [], [], _ => true
  | w :: ws, .plain rhs :: sps, idx =>
      decide (w = rhs) && withStrictNat (idx + 1) fun idx' => checkWSpecsZAux wt st ws sps idx'
  | w :: ws, .nrmExpr e :: sps, idx =>
      if isCanonCS3 w then
        match wt.getOpt idx, st.getOpt idx, evalPExprZ wt st e with
        | some wz, some Sw, some (ez, Se) =>
            decide (scaleCS3Z Se wz = scaleCS3Z Sw ez) &&
            withStrictNat (idx + 1) fun idx' => checkWSpecsZAux wt st ws sps idx'
        | _, _, _ => false
      else false
  | _, _, _ => false

def checkWSpecsZ (W : List CS3) (S_W : List ℤ) (specs : List WSpecZ) : Bool :=
  match buildWTreeZ W S_W 0 .leaf .leaf with
  | none => false
  | some (wt, st) => checkWSpecsZAux wt st W specs 0

theorem checkWSpecsZAux_sound {W0 : List CS3} {wt : ITree CS3Z} {st : ITree ℤ}
    (hnone : ∀ i, W0.length ≤ i → wt.getOpt i = none)
    (hinv : ∀ i < W0.length, ∃ pz s, wt.getOpt i = some pz ∧ st.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W0.getD i []) * (s : ℚ)) :
    ∀ (ws : List CS3) (sps : List WSpecZ) (idx : ℕ),
    (∀ d < ws.length, W0.getD (idx + d) [] = ws.getD d []) →
    checkWSpecsZAux wt st ws sps idx = true →
    ∀ d < sps.length, W0.getD (idx + d) [] = evalWSpecZ (fun i => W0.getD i []) (sps.getD d (.plain []))
  | [], [], _, _, _, d, hd => by simp at hd
  | [], _ :: _, _, _, h, _, _ => by simp [checkWSpecsZAux] at h
  | _ :: _, [], _, _, h, _, _ => by simp [checkWSpecsZAux] at h
  | w :: ws, .plain rhs :: sps, idx, hW, h, d, hd => by
      simp only [checkWSpecsZAux, withStrictNat_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      have hw0 : W0.getD idx [] = w := by simpa using hW 0 (by simp)
      have hW' : ∀ d' < ws.length, W0.getD (idx + 1 + d') [] = ws.getD d' [] := by
        intro d' hd'; have := hW (d' + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d'] using this
      cases d with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero, evalWSpecZ]
          rw [hw0, h.1]
      | succ d' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hd
          have hrec := checkWSpecsZAux_sound hnone hinv ws sps (idx + 1) hW' h.2 d' hd
          simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hrec
  | w :: ws, .nrmExpr e :: sps, idx, hW, h, d, hd => by
      simp only [checkWSpecsZAux] at h
      split_ifs at h with hcanW
      have hidx : idx < W0.length := by
        by_contra hge
        rw [hnone idx (by omega)] at h
        simp at h
      obtain ⟨wz, Sw, hwt, hst, hSw, hsumW⟩ := hinv idx hidx
      rw [hwt, hst] at h
      cases he : evalPExprZ wt st e with
      | none => simp [he] at h
      | some pe =>
        obtain ⟨ez, Se⟩ := pe
        rw [he] at h
        simp only [withStrictNat_eq, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨heqZ, htail⟩ := h
        have hw0 : W0.getD idx [] = w := by simpa using hW 0 (by simp)
        have hW' : ∀ d' < ws.length, W0.getD (idx + 1 + d') [] = ws.getD d' [] := by
          intro d' hd'; have := hW (d' + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 d'] using this
        cases d with
        | zero =>
            simp only [Nat.add_zero, List.getD_cons_zero, evalWSpecZ]
            obtain ⟨hSe, hsumE⟩ := evalPExprZ_sound hnone hinv e ez Se he
            have hcan0 : CanonCS3 (W0.getD idx []) := by
              rw [hw0]; exact isCanonCS3_sound hcanW
            refine canon_cs3_eq_of_lsumQ hcan0 (nrm3_canon _) (fun f => ?_)
            rw [lsumQ_nrm3]
            have h1 := congrArg (lsum3Z f) heqZ
            rw [lsum3Z_scaleCS3Z, lsum3Z_scaleCS3Z, hsumW f, hsumE f] at h1
            have hSw0 : (Sw : ℚ) ≠ 0 := by exact_mod_cast hSw.ne'
            have hSe0 : (Se : ℚ) ≠ 0 := by exact_mod_cast hSe.ne'
            have hmul : (lsumQ f (W0.getD idx []) - lsumQ f (e.toCS3 (fun i => W0.getD i []))) *
                ((Sw : ℚ) * (Se : ℚ)) = 0 := by linear_combination h1
            rcases mul_eq_zero.mp hmul with hdiff | hprod
            · exact sub_eq_zero.mp hdiff
            · exact absurd hprod (mul_ne_zero hSw0 hSe0)
        | succ d' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hd
            have hrec := checkWSpecsZAux_sound hnone hinv ws sps (idx + 1) hW' htail d' hd
            simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hrec

theorem checkWSpecsZ_eval {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k : ℕ) (sp : WSpecZ)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = sp) :
    W.getD k [] = evalWSpecZ (fun i => W.getD i []) sp := by
  unfold checkWSpecsZ at h
  cases hb : buildWTreeZ W S_W 0 .leaf .leaf with
  | none => simp [hb] at h
  | some p =>
      obtain ⟨wt, st⟩ := p
      rw [hb] at h
      have hnone := buildWTreeZ_none W S_W 0 .leaf .leaf wt st (fun _ _ => rfl) hb
      have hinv := buildWTreeZ_sound W W S_W 0 .leaf .leaf wt st
        (fun _ hi => by omega) (fun d _ => by simp) hb
      simp only [Nat.zero_add] at hnone hinv
      have h0 := checkWSpecsZAux_sound hnone hinv W specs 0 (fun d _ => by simp) h k hk
      rw [Nat.zero_add, hsp] at h0
      exact h0

/-! ## 3. Compact `PExpr` Builders & Drop-In Extraction Theorems -/

def pLin : List (ℤ × ℚ × PExpr) → PExpr
  | [] => .linNil
  | (s, q, e) :: rest => .linCons s q e (pLin rest)

def pUVT_cc (Su Sv St : ℤ) (X : UVT) : PExpr :=
  .nrm (pLin [(1, 1, .raw St X.t), (1, -1, .nrm (.mul (.raw Su X.u) (.raw Sv X.v)))])

def pUVT_su (Su : ℤ) (X : UVT) : PExpr :=
  .nrm (pLin [(1, 1, .raw 1 one3), (1, -1, .nrm (.mul (.raw Su X.u) (.raw Su X.u)))])

def pUVT_sv (Sv : ℤ) (X : UVT) : PExpr :=
  .nrm (pLin [(1, 1, .raw 1 one3), (1, -1, .nrm (.mul (.raw Sv X.v) (.raw Sv X.v)))])

def pUVT_zz (Su Sv : ℤ) (X : UVT) : PExpr :=
  .nrm (.mul (pUVT_su Su X) (pUVT_sv Sv X))

theorem pLin2_toCS3 (g : ℕ → CS3) (s1 : ℤ) (q1 : ℚ) (e1 : PExpr) (s2 : ℤ) (q2 : ℚ) (e2 : PExpr) :
    (pLin [(s1, q1, e1), (s2, q2, e2)]).toCS3 g = lin3 [(q1, e1.toCS3 g), (q2, e2.toCS3 g)] := by
  simp [pLin, PExpr.toCS3, lin3]

theorem pLin4_toCS3 (g : ℕ → CS3)
    (s1 : ℤ) (q1 : ℚ) (e1 : PExpr) (s2 : ℤ) (q2 : ℚ) (e2 : PExpr)
    (s3 : ℤ) (q3 : ℚ) (e3 : PExpr) (s4 : ℤ) (q4 : ℚ) (e4 : PExpr) :
    (pLin [(s1, q1, e1), (s2, q2, e2), (s3, q3, e3), (s4, q4, e4)]).toCS3 g =
      lin3 [(q1, e1.toCS3 g), (q2, e2.toCS3 g), (q3, e3.toCS3 g), (q4, e4.toCS3 g)] := by
  simp [pLin, PExpr.toCS3, lin3]

theorem pUVT_cc_toCS3 (g : ℕ → CS3) (Su Sv St : ℤ) (X : UVT) :
    (pUVT_cc Su Sv St X).toCS3 g = X.cc := by
  unfold pUVT_cc UVT.cc UVT.uv linN mulN
  dsimp only [PExpr.toCS3]; apply congrArg nrm3
  rw [pLin2_toCS3]; rfl

theorem pUVT_su_toCS3 (g : ℕ → CS3) (Su : ℤ) (X : UVT) :
    (pUVT_su Su X).toCS3 g = X.su := by
  unfold pUVT_su UVT.su linN mulN
  dsimp only [PExpr.toCS3]; apply congrArg nrm3
  rw [pLin2_toCS3]; rfl

theorem pUVT_sv_toCS3 (g : ℕ → CS3) (Sv : ℤ) (X : UVT) :
    (pUVT_sv Sv X).toCS3 g = X.sv := by
  unfold pUVT_sv UVT.sv linN mulN
  dsimp only [PExpr.toCS3]; apply congrArg nrm3
  rw [pLin2_toCS3]; rfl

theorem pUVT_zz_toCS3 (g : ℕ → CS3) (Su Sv : ℤ) (X : UVT) :
    (pUVT_zz Su Sv X).toCS3 g = X.zz := by
  dsimp only [pUVT_zz, PExpr.toCS3]
  rw [pUVT_su_toCS3, pUVT_sv_toCS3]; rfl

def wspecZ_plain (rhs : CS3) : WSpecZ := .plain rhs

def wspecZ_powStep (Sx : ℤ) (x : CS3) (prev : ℕ) : WSpecZ :=
  .nrmExpr (.mul (.wref prev) (.raw Sx x))

def wspecZ_q2 (Su Sv St : ℤ) (X : UVT) (idx1 : ℕ) : WSpecZ :=
  .nrmExpr (pLin [(1, 2, .nrm (.mul (pUVT_cc Su Sv St X) (.wref idx1))),
                  (1, -1, .nrm (.mul (pUVT_zz Su Sv X) (.raw 1 one3)))])

def wspecZ_qStep (Su Sv St : ℤ) (X : UVT) (idx1 idx2 : ℕ) : WSpecZ :=
  .nrmExpr (pLin [(1, 2, .nrm (.mul (pUVT_cc Su Sv St X) (.wref idx2))),
                  (1, -1, .nrm (.mul (pUVT_zz Su Sv X) (.wref idx1)))])

def wspecZ_leg2 (Sx : ℤ) (x : CS3) (idx1 : ℕ) : WSpecZ :=
  .nrmExpr (pLin [(2, (3 : ℚ) / 2, .nrm (.mul (.raw Sx x) (.wref idx1))),
                  (2, -((1 : ℚ) / 2), .raw 1 one3)])

def wspecZ_legStep (Sx : ℤ) (x : CS3) (n idx1 idx2 : ℕ) : WSpecZ :=
  .nrmExpr (pLin [(n + 2, (2 * n + 3 : ℚ) / (n + 2), .nrm (.mul (.raw Sx x) (.wref idx2))),
                  (n + 2, -((n + 1 : ℚ) / (n + 2)), .wref idx1)])

def wspecZ_mulTou (Su Sv St Sg : ℤ) (u v t tg : CS3) : WSpecZ :=
  .nrmExpr (.mul (pLin [(1, 1, .raw Sv v), (1, -1, .mul (.raw Su u) (.raw St t))]) (.raw Sg tg))

def wspecZ_mulSumTou (Su Sv Sg : ℤ) (u v tg : CS3) : WSpecZ :=
  .nrmExpr (.mul (pLin [(1, 1, .raw Su u), (1, 1, .raw Sv v)]) (.raw Sg tg))

def wspecZ_dirPoly (Su Sv Sg Sf Sdg Sdf : ℤ)
    (sc : Scheme) (ga gb gt n : ℕ) (g ff : List ℚ) (dg df σ : ℚ) : WSpecZ :=
  let U := uvt sc ga gb gt
  let wE := pLin [(1, 1, .raw Su U.u), (1, -1, .raw Sv U.v)]
  let w2E := PExpr.mul wE wE
  let uv2E := pLin [(2, 1 / 2, .mul (.raw Su U.u) (.raw Su U.u)),
                    (2, 1 / 2, .mul (.raw Sv U.v) (.raw Sv U.v))]
  .nrmExpr (pLin [(Sdg, dg, w2E), (Sdf, df, uv2E),
                  (1, σ, .mul w2E (.raw Sg (tou3 g n))),
                  (1, -σ, .mul uv2E (.raw Sf (tou3 ff n)))])

theorem checkWSpecsZ_plain {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k : ℕ) (rhs : CS3)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .plain rhs) :
    W.getD k [] = rhs :=
  checkWSpecsZ_eval h k (.plain rhs) hk hsp

theorem checkWSpecsZ_nrm {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k : ℕ) (e : PExpr)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .nrmExpr e) :
    W.getD k [] = nrm3 (e.toCS3 (fun i => W.getD i [])) :=
  checkWSpecsZ_eval h k (.nrmExpr e) hk hsp

theorem checkWSpecsZ_powStep {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k prev deg : ℕ) (Sx : ℤ) (x : CS3)
    (hprev : W.getD prev [] = powN x deg)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_powStep Sx x prev) :
    W.getD k [] = powN x (deg + 1) := by
  rw [checkWSpecsZ_eval h k (wspecZ_powStep Sx x prev) hk hsp]
  dsimp only [wspecZ_powStep, evalWSpecZ, PExpr.toCS3]
  rw [hprev]
  rfl

theorem checkWSpecsZ_q2 {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k idx1 : ℕ) (Su Sv St : ℤ) (X : UVT)
    (h1 : W.getD idx1 [] = X.q 1)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_q2 Su Sv St X idx1) :
    W.getD k [] = X.q 2 := by
  rw [checkWSpecsZ_eval h k (wspecZ_q2 Su Sv St X idx1) hk hsp]
  have hq1 : X.q 1 = X.cc := rfl
  have hq2 : X.q 2 = linN [(2, mulN X.cc X.cc), (-1, mulN X.zz one3)] := by
    unfold UVT.q
    dsimp only [UVT.qpair]
  rw [hq2]; unfold wspecZ_q2 evalWSpecZ linN
  apply congrArg nrm3
  rw [pLin2_toCS3]
  dsimp only [PExpr.toCS3]
  rw [pUVT_cc_toCS3, pUVT_zz_toCS3, h1, hq1]
  rfl

theorem checkWSpecsZ_qStep {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k l idx1 idx2 : ℕ) (Su Sv St : ℤ) (X : UVT)
    (h1 : W.getD idx1 [] = X.q l) (h2 : W.getD idx2 [] = X.q (l + 1))
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_qStep Su Sv St X idx1 idx2) :
    W.getD k [] = X.q (l + 2) := by
  rw [checkWSpecsZ_eval h k (wspecZ_qStep Su Sv St X idx1 idx2) hk hsp]
  have hql : X.q (l + 2) = linN [(2, mulN X.cc (X.q (l + 1))), (-1, mulN X.zz (X.q l))] := by
    unfold UVT.q
    dsimp only [UVT.qpair]
  rw [hql]; unfold wspecZ_qStep evalWSpecZ linN
  apply congrArg nrm3
  rw [pLin2_toCS3]
  dsimp only [PExpr.toCS3]
  rw [pUVT_cc_toCS3, pUVT_zz_toCS3, h1, h2]
  rfl

theorem checkWSpecsZ_leg2 {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k idx1 : ℕ) (Sx : ℤ) (x : CS3)
    (h1 : W.getD idx1 [] = (Thomson.Cap55.legS x 1).1)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_leg2 Sx x idx1) :
    W.getD k [] = (Thomson.Cap55.legS x 2).1 := by
  rw [checkWSpecsZ_eval h k (wspecZ_leg2 Sx x idx1) hk hsp]
  have hx1 : (Thomson.Cap55.legS x 1).1 = x := rfl
  have hx2 : (Thomson.Cap55.legS x 2).1 =
      linN [((2 * (0 : ℕ) + 3 : ℚ) / ((0 : ℕ) + 2), mulN x x), (-(((0 : ℕ) + 1 : ℚ) / ((0 : ℕ) + 2)), one3)] := rfl
  rw [hx2]; unfold wspecZ_leg2 evalWSpecZ linN mulN
  apply congrArg nrm3
  rw [pLin2_toCS3]
  dsimp only [PExpr.toCS3]
  rw [h1, hx1]
  congr 1; norm_num

theorem checkWSpecsZ_legStep {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k n idx1 idx2 : ℕ) (Sx : ℤ) (x : CS3)
    (h1 : W.getD idx1 [] = (Thomson.Cap55.legS x n).1)
    (h2 : W.getD idx2 [] = (Thomson.Cap55.legS x (n + 1)).1)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_legStep Sx x n idx1 idx2) :
    W.getD k [] = (Thomson.Cap55.legS x (n + 2)).1 := by
  rw [checkWSpecsZ_eval h k (wspecZ_legStep Sx x n idx1 idx2) hk hsp]
  have hstep : (Thomson.Cap55.legS x (n + 2)).1 =
      linN [((2 * n + 3 : ℚ) / (n + 2), mulN x (Thomson.Cap55.legS x (n + 1)).1),
            (-((n + 1 : ℚ) / (n + 2)), (Thomson.Cap55.legS x n).1)] := by
    show (Thomson.Cap55.legS x (n + 1)).2 = _
    dsimp only [Thomson.Cap55.legS]
  rw [hstep]; unfold wspecZ_legStep evalWSpecZ linN mulN
  apply congrArg nrm3
  rw [pLin2_toCS3]
  dsimp only [PExpr.toCS3]
  rw [h1, h2]

theorem checkWSpecsZ_mulTou {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k : ℕ) (Su Sv St Sg : ℤ) (u v t tg : CS3)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_mulTou Su Sv St Sg u v t tg) :
    W.getD k [] = nrm3 (mul3 (lin3 [(1, v), (-1, mul3 u t)]) tg) := by
  rw [checkWSpecsZ_eval h k (wspecZ_mulTou Su Sv St Sg u v t tg) hk hsp]
  unfold wspecZ_mulTou evalWSpecZ
  apply congrArg nrm3
  dsimp only [PExpr.toCS3]
  rw [pLin2_toCS3]
  rfl

theorem checkWSpecsZ_mulSumTou {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k : ℕ) (Su Sv Sg : ℤ) (u v tg : CS3)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = wspecZ_mulSumTou Su Sv Sg u v tg) :
    W.getD k [] = nrm3 (mul3 (lin3 [(1, u), (1, v)]) tg) := by
  rw [checkWSpecsZ_eval h k (wspecZ_mulSumTou Su Sv Sg u v tg) hk hsp]
  unfold wspecZ_mulSumTou evalWSpecZ
  apply congrArg nrm3
  dsimp only [PExpr.toCS3]
  rw [pLin2_toCS3]
  rfl

theorem checkWSpecsZ_dirPoly {W : List CS3} {S_W : List ℤ} {specs : List WSpecZ}
    (h : checkWSpecsZ W S_W specs = true) (k : ℕ) (Su Sv Sg Sf Sdg Sdf : ℤ)
    (sc : Scheme) (ga gb gt n : ℕ) (g ff : List ℚ) (dg df σ : ℚ)
    (hk : k < specs.length)
    (hsp : specs.getD k (.plain []) = wspecZ_dirPoly Su Sv Sg Sf Sdg Sdf sc ga gb gt n g ff dg df σ) :
    W.getD k [] = nrm3 (dirPoly sc ga gb gt n g ff dg df σ) := by
  rw [checkWSpecsZ_eval h k (wspecZ_dirPoly Su Sv Sg Sf Sdg Sdf sc ga gb gt n g ff dg df σ) hk hsp]
  unfold wspecZ_dirPoly evalWSpecZ dirPoly
  apply congrArg nrm3
  dsimp only
  rw [pLin4_toCS3]
  simp only [PExpr.toCS3, pLin2_toCS3]

end Thomson.CapFast
