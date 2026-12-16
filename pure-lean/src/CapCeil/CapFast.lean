import CapCeil.Cap3Row
import CapCeil.DC2Fast

/-! # Pure-Kernel Fast Certificate Unpackers, `mkPB` Soundness, and Scaled-`ℤ` Sparse `DualCert` Checker

100% pure-kernel (`0 sorry`, `0 native_decide`, `0 custom axiom`):
1. `Thomson.CapFast`:
   - `unpackVarints`, `unpackL8`, `unpackW8`, `unpackRow8`, `unpackNN8`: native GMP hex varint decoders
     (zero `String` unfolding in the kernel, O(1) stack depth).
   - `keysOK`, `blkKeysOK`, `blockOK_of_mkPB`, `allBlkKeysOK_get`: proves `blockOK = true` for
     `Thomson.Cap3.mkPB` blocks purely from batched degree-support key checks (zero `ℚ` arithmetic,
     single `W` decode per window).
   - `checkWList`, `checkWList_get`: proves all `wchk_i` polynomial identities from a single batched
     `W` decode per window.
2. `Thomson.DualCert`:
   - `checkIntBlks` / `checkInt` + `check_of_checkIntBlks` / `check_of_checkInt`: pure-`ℤ` sparse
     balanced-merge evaluator for `DualCert.Cert` (zero `ℚ` arithmetic, zero `Nat.gcd`,
     O(nnz log M) sparse `Int.add` merges).
-/

namespace Thomson.CapFast
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.Cap3

/-! ## 1. Native GMP Hex Varint Decoders -/

def unpackChunk : ℕ → ℕ → ℕ → ℕ → List ℤ → (ℕ × ℕ × List ℤ)
  | 0, _, cur, sh, acc => (cur, sh, acc)
  | fuel + 1, w, cur, sh, acc =>
      if Nat.ble w 1 then (cur, sh, acc)
      else
        let b := Nat.land w 255
        let w2 := Nat.shiftRight w 8
        let cur2 := Nat.lor cur (Nat.shiftLeft (Nat.land b 127) sh)
        if Nat.ble 128 b then
          unpackChunk fuel w2 cur2 (Nat.add sh 7) acc
        else
          let mag := Nat.shiftRight cur2 1
          let v : ℤ := if Nat.beq (Nat.land cur2 1) 1 then Int.negSucc mag else Int.ofNat mag
          unpackChunk fuel w2 0 0 (v :: acc)

def unpackVarintsAux : List ℕ → ℕ → ℕ → List ℤ → List ℤ
  | [], _, _, acc => acc.reverse
  | w :: ws, cur, sh, acc =>
      let (cur2, sh2, acc2) := unpackChunk 300 w cur sh acc
      unpackVarintsAux ws cur2 sh2 acc2

def unpackVarints (ws : List ℕ) : List ℤ :=
  unpackVarintsAux ws 0 0 []

def unflattenLZ : ℕ → ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | 0, _, _, acc => acc.reverse
  | rem + 1, n, xs, acc =>
      let i := n - (rem + 1)
      let row := xs.take (i + 1) ++ List.replicate (n - (i + 1)) (0 : ℤ)
      unflattenLZ rem n (xs.drop (i + 1)) (row :: acc)

def unpackL8 (n : ℕ) (ws : List ℕ) : List (List ℤ) :=
  unflattenLZ n n (unpackVarints ws) []

def decodeTermsZ : ℕ → List ℤ → List (K3 × ℚ) → (List (K3 × ℚ) × List ℤ)
  | 0, xs, acc => (acc.reverse, xs)
  | m + 1, k1 :: k2 :: k3 :: num :: den :: rest, acc =>
      decodeTermsZ m rest (((k1.toNat, k2.toNat, k3.toNat), mkRat num den.toNat) :: acc)
  | _, xs, acc => (acc.reverse, xs)

def decodeWZ : ℕ → List ℤ → List CS3 → List CS3
  | 0, _, acc => acc.reverse
  | nw + 1, cnt :: rest, acc =>
      let (p, rest') := decodeTermsZ cnt.toNat rest []
      decodeWZ nw rest' (p :: acc)
  | _, _, acc => acc.reverse

def unpackW8 (nw : ℕ) (ws : List ℕ) : List CS3 :=
  decodeWZ nw (unpackVarints ws) []

def decodeRowZ : ℕ → List ℤ → List (ℕ × ℚ) → (Row × List ℤ)
  | 0, xs, acc => (acc.reverse, xs)
  | m + 1, col :: num :: den :: rest, acc =>
      decodeRowZ m rest ((col.toNat, mkRat num den.toNat) :: acc)
  | _, xs, acc => (acc.reverse, xs)

def unpackRow8 (cnt : ℕ) (ws : List ℕ) : Row :=
  (decodeRowZ cnt (unpackVarints ws) []).1

def decodeNNZ : ℕ → List ℤ → List (ℚ × Row) → List (ℚ × Row)
  | 0, _, acc => acc.reverse
  | m + 1, wnum :: wden :: cnt :: rest, acc =>
      let (r, rest') := decodeRowZ cnt.toNat rest []
      decodeNNZ m rest' ((mkRat wnum wden.toNat, r) :: acc)
  | _, _, acc => acc.reverse

def unpackNN8 (cnt : ℕ) (ws : List ℕ) : List (ℚ × Row) :=
  decodeNNZ cnt (unpackVarints ws) []

/-! ## 2. Zero-`ℚ` `blockOK` Verification & Batched `W` Checks -/

def pr3Keys (k l : K3) : List K3 :=
  [(k.1 + l.1, k.2.1 + l.2.1, k.2.2 + l.2.2), (k.1 + l.1, k.2.1 + l.2.1, dist k.2.2 l.2.2),
   (k.1 + l.1, dist k.2.1 l.2.1, k.2.2 + l.2.2), (k.1 + l.1, dist k.2.1 l.2.1, dist k.2.2 l.2.2),
   (dist k.1 l.1, k.2.1 + l.2.1, k.2.2 + l.2.2), (dist k.1 l.1, k.2.1 + l.2.1, dist k.2.2 l.2.2),
   (dist k.1 l.1, dist k.2.1 l.2.1, k.2.2 + l.2.2), (dist k.1 l.1, dist k.2.1 l.2.1, dist k.2.2 l.2.2)]

def keysOK (supp : ℕ → K3 → Bool) (W : List CS3) (ps : List Part) : Bool :=
  ps.all (fun p =>
    let ks12 := pr3Keys p.k1 p.k2
    let ws := W.getD p.w []
    ks12.all (fun k12 => ws.all (fun ew => (pr3Keys k12 ew.1).all (supp p.g))))

def blkKeysOK (supp : ℕ → K3 → Bool) (W : List CS3) (n : ℕ) (sp : BSpec) : Bool :=
  (List.range n).all (fun j => (List.range (j + 1)).all (fun i => keysOK supp W (sp.parts i j)))

theorem mem_insG_fst {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (c : κ) (v : ℚ) :
    ∀ (l : List (κ × ℚ)) (k : κ), k ∈ (insG lt c v l).map Prod.fst ↔ k = c ∨ k ∈ l.map Prod.fst
  | [], k => by simp [insG]
  | (c', v') :: rest, k => by
      simp only [insG]
      by_cases h1 : c = c'
      · subst h1; simp only [↓reduceIte, List.map_cons, List.mem_cons]; tauto
      · simp only [if_neg h1]
        by_cases h2 : lt c c' = true
        · simp only [if_pos h2, List.map_cons, List.mem_cons]
        · simp only [if_neg h2, List.map_cons, List.mem_cons, mem_insG_fst lt c v rest k]; tauto

theorem mem_mergeG_fst {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) :
    ∀ (a b : List (κ × ℚ)) (k : κ), k ∈ (mergeG lt a b).map Prod.fst ↔ k ∈ a.map Prod.fst ∨ k ∈ b.map Prod.fst
  | [], b, k => by simp [mergeG]
  | e :: a, b, k => by
      show k ∈ (insG lt e.1 e.2 (mergeG lt a b)).map Prod.fst ↔ _
      rw [mem_insG_fst, mem_mergeG_fst lt a b k]
      simp only [List.map_cons, List.mem_cons]
      tauto

theorem mem_normG_fst {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) :
    ∀ (d : ℕ) (r : List (κ × ℚ)) (k : κ), k ∈ (normG lt d r).map Prod.fst ↔ k ∈ r.map Prod.fst
  | 0, r, k => by show k ∈ (mergeG lt r []).map Prod.fst ↔ _; simp [mem_mergeG_fst]
  | d + 1, r, k => by
      simp only [normG]
      split_ifs
      · simp [mem_mergeG_fst]
      · rw [mem_mergeG_fst, mem_normG_fst lt d, mem_normG_fst lt d, ← List.mem_append,
          ← List.map_append, List.take_append_drop]

theorem mem_nrm3_fst {r : CS3} {e : K3 × ℚ} (he : e ∈ nrm3 r) : e.1 ∈ r.map Prod.fst := by
  have h1 : e ∈ normG lt3 12 r := List.mem_of_mem_filter he
  have h2 : ∀ (d : ℕ) (s : CS3) (x : K3 × ℚ), x ∈ normG lt3 d s → x.1 ∈ s.map Prod.fst :=
    fun d s x hx => (mem_normG_fst lt3 d s x.1).mp (List.mem_map_of_mem hx)
  exact h2 12 r e h1

theorem pr3_map_fst (k l : K3) (q : ℚ) : (pr3 k l q).map Prod.fst = pr3Keys k l := rfl

theorem mem_mul3_fst {a b : CS3} {k : K3} (h : k ∈ (mul3 a b).map Prod.fst) :
    ∃ ea ∈ a, ∃ eb ∈ b, k ∈ pr3Keys ea.1 eb.1 := by
  simp only [mul3, List.mem_map, List.mem_flatMap] at h
  obtain ⟨⟨k', q'⟩, ⟨ea, hea, eb, heb, hpr⟩, hk⟩ := h
  dsimp only at hk
  subst hk
  refine ⟨ea, hea, eb, heb, ?_⟩
  rw [← pr3_map_fst ea.1 eb.1 (ea.2 * eb.2 / 8)]
  exact List.mem_map_of_mem hpr

theorem keysOK_partsOK (supp : ℕ → K3 → Bool) (W : List CS3) (ps : List Part)
    (h : keysOK supp W ps = true) : partsOK supp W ps = true := by
  simp only [keysOK, partsOK, List.all_eq_true] at h ⊢
  intro p hp e he
  have he3 : e.1 ∈ (mul3 (nrm3 (mul3 (mono3 p.k1) (mono3 p.k2))) (W.getD p.w [])).map Prod.fst :=
    mem_nrm3_fst he
  obtain ⟨e12, he12, ew, hew, hk⟩ := mem_mul3_fst he3
  have he12' : e12.1 ∈ (mul3 (mono3 p.k1) (mono3 p.k2)).map Prod.fst :=
    mem_nrm3_fst he12
  obtain ⟨ea, hea, eb, heb, hk12⟩ := mem_mul3_fst he12'
  simp only [mono3, List.mem_singleton] at hea heb
  subst hea; subst heb
  exact h p hp e12.1 hk12 ew hew e.1 hk

theorem getD_idxOf_of_mem {c : ℕ} {cols : List ℕ} (hc : c ∈ cols) :
    cols.getD (cols.idxOf c) 0 = c := by
  have hlt : cols.idxOf c < cols.length := List.idxOf_lt_length_of_mem hc
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

theorem blockOK_mkPB (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (W : List CS3)
    (n : ℕ) (L : List (List ℤ)) (sp : BSpec)
    (h : (List.range n).all (fun j => (List.range (j + 1)).all (fun i => partsOK supp W (sp.parts i j))) = true) :
    blockOK mom supp W (mkPB mom W n L sp).cols (mkPB mom W n L sp).rows (mkPB mom W n L sp).n sp = true := by
  simp only [blockOK, mkPB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h ⊢
  intro j hj i hi
  refine ⟨h j hj i hi, ?_⟩
  set gRows := (List.range n).map (fun j => (List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j)))
  set rawCols := gRows.flatMap (fun col => col.flatMap (fun r => r.map Prod.fst))
  set cols := (normG ltN 14 (rawCols.map (fun c => (c, (1 : ℚ))))).map Prod.fst
  set rows := gRows.map (fun col => col.map (fun r => r.map (fun e => (cols.idxOf e.1, e.2))))
  have hlen1 : rows.length = n := by simp [rows, gRows]
  have hrow_j : rows.getD j [] =
      ((List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j))).map
        (fun r => r.map (fun e => (cols.idxOf e.1, e.2))) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [rows, gRows]
  have hrow_ij : rowAt rows i j = (entryRow mom W (sp.parts i j)).map (fun e => (cols.idxOf e.1, e.2)) := by
    unfold rowAt
    rw [hrow_j, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [hrow_ij]
  unfold relabel
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (entryRow mom W (sp.parts i j))]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, id_eq]
  have hmem_raw : e.1 ∈ rawCols := by
    rw [List.mem_flatMap]
    refine ⟨(List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j)), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · rw [List.mem_flatMap]
      refine ⟨entryRow mom W (sp.parts i j), ?_, List.mem_map_of_mem he⟩
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hmem_cols : e.1 ∈ cols := by
    have hnorm : ∀ (d : ℕ) (s : List (ℕ × ℚ)) (c : ℕ), c ∈ s.map Prod.fst → c ∈ (normG ltN d s).map Prod.fst :=
      fun d s c hc => (mem_normG_fst ltN d s c).mpr hc
    apply hnorm 14 (rawCols.map (fun c => (c, (1 : ℚ)))) e.1
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact ⟨e.1, hmem_raw, rfl⟩
  exact Prod.ext (getD_idxOf_of_mem hmem_cols) rfl

theorem blockOK_of_mkPB (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (W : List CS3)
    (n : ℕ) (L : List (List ℤ)) (sp : BSpec) (h : blkKeysOK supp W n sp = true) :
    blockOK mom supp W (mkPB mom W n L sp).cols (mkPB mom W n L sp).rows (mkPB mom W n L sp).n sp = true := by
  apply blockOK_mkPB
  simp only [blkKeysOK, List.all_eq_true] at h ⊢
  intro j hj i hi
  exact keysOK_partsOK supp W _ (h j hj i hi)

def allBlkKeysOK (supp : ℕ → K3 → Bool) (W : List CS3) (specs : List (ℕ × BSpec)) : Bool :=
  specs.all (fun ns => blkKeysOK supp W ns.1 ns.2)

theorem allBlkKeysOK_get (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (W : List CS3)
    (specs : List (ℕ × BSpec)) (h : allBlkKeysOK supp W specs = true)
    (k : ℕ) (L : List (List ℤ)) (n : ℕ) (sp : BSpec)
    (hlen : k < specs.length) (hsp : specs.getD k (0, .loc 0 [] 0) = (n, sp)) :
    blockOK mom supp W (mkPB mom W n L sp).cols (mkPB mom W n L sp).rows (mkPB mom W n L sp).n sp = true := by
  apply blockOK_of_mkPB
  unfold allBlkKeysOK at h
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem _ _ hlen] at hsp
  have hmem : (n, sp) ∈ specs := by rw [← hsp]; exact List.getElem_mem hlen
  exact h (n, sp) hmem

theorem allBlkKeysOK_get_eq (mom : ℕ → K3 → Row) (supp : ℕ → K3 → Bool) (W : List CS3)
    (specs : List (ℕ × BSpec)) (h : allBlkKeysOK supp W specs = true)
    (k : ℕ) (b : PB) (L : List (List ℤ)) (n : ℕ) (sp : BSpec)
    (hb : b = mkPB mom W n L sp)
    (hlen : k < specs.length) (hsp : specs.getD k (0, .loc 0 [] 0) = (n, sp)) :
    blockOK mom supp W b.cols b.rows b.n sp = true := by
  rw [hb]
  exact allBlkKeysOK_get mom supp W specs h k L n sp hlen hsp

def allNNKeysOK (supp : ℕ → K3 → Bool) (W : List CS3) (nnSpecs : List (List Part)) : Bool :=
  nnSpecs.all (keysOK supp W)

theorem allNNKeysOK_get (supp : ℕ → K3 → Bool) (W : List CS3) (nnSpecs : List (List Part))
    (h : allNNKeysOK supp W nnSpecs = true)
    (k : ℕ) (ps : List Part)
    (hlen : k < nnSpecs.length) (hsp : nnSpecs.getD k [] = ps) :
    partsOK supp W ps = true := by
  apply keysOK_partsOK
  unfold allNNKeysOK at h
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem _ _ hlen] at hsp
  have hmem : ps ∈ nnSpecs := by rw [← hsp]; exact List.getElem_mem hlen
  exact h ps hmem

def checkWList (W : List CS3) (targets : List (ℕ × CS3)) : Bool :=
  targets.all (fun p => decide (W.getD p.1 [] = p.2))

theorem checkWList_get (W : List CS3) (targets : List (ℕ × CS3))
    (h : checkWList W targets = true)
    (k idx : ℕ) (rhs : CS3)
    (hlen : k < targets.length) (ht : targets.getD k (0, []) = (idx, rhs)) :
    W.getD idx [] = rhs := by
  unfold checkWList at h
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem _ _ hlen] at ht
  have hmem : (idx, rhs) ∈ targets := by rw [← ht]; exact List.getElem_mem hlen
  exact of_decide_eq_true (h (idx, rhs) hmem)

end Thomson.CapFast

/-! ## 3. Pure-Kernel Scaled-`ℤ` Sparse `DualCert` Checker (`checkIntBlks` / `checkInt`) -/

namespace Thomson.DualCert

abbrev RowZ := List (ℕ × ℤ)

def D_z : ℤ := (4 ^ 40 : ℤ) * 3260954456333195553
def r2_denZ : ℤ := 2305843009213693952

theorem S4_mul_r2 : S4 * r2 = (D_z : ℚ) / (r2_denZ : ℚ) := by
  unfold S4 r2 D_z r2_denZ; norm_num

def dotZAux : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => dotZAux as bs (acc + a * b)
  | _, _, acc => acc

def dotZ (l1 l2 : List ℤ) : ℤ := dotZAux l1 l2 0

theorem dotZAux_eq : ∀ (l1 l2 : List ℤ) (acc : ℤ),
    dotZAux l1 l2 acc = acc + (List.zipWith (· * ·) l1 l2).sum
  | [], _, acc => by simp [dotZAux]
  | _ :: _, [], acc => by simp [dotZAux]
  | a :: as, b :: bs, acc => by
      simp only [dotZAux, List.zipWith_cons_cons, List.sum_cons, dotZAux_eq as bs (acc + a * b)]
      ring

theorem dotZ_eq (l1 l2 : List ℤ) : dotZ l1 l2 = (List.zipWith (· * ·) l1 l2).sum := by
  unfold dotZ; rw [dotZAux_eq, zero_add]

def zInt (mul_z : ℤ) (b : PB) (i j : ℕ) : ℤ :=
  (if i = j then (1 : ℤ) else 2) * dotZ (Lrow b i) (Lrow b j) * (r2_denZ * mul_z)

theorem zInt_cast {D_w : ℤ} (b : PB) (i j : ℕ) (hdiv : D_w % D_z = 0) :
    ((zInt (D_w / D_z) b i j : ℤ) : ℚ) = zq b i j * (D_w : ℚ) := by
  have hDw : D_z * (D_w / D_z) = D_w := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv)
  have hDz0 : (D_z : ℚ) ≠ 0 := by unfold D_z; norm_num
  have hS40 : S4 ≠ 0 := by unfold S4; norm_num
  have hr20 : r2 ≠ 0 := by unfold r2; norm_num
  have hscale : (r2_denZ : ℚ) * ((D_w / D_z : ℤ) : ℚ) = (D_w : ℚ) / (S4 * r2) := by
    rw [S4_mul_r2, div_div_eq_mul_div, eq_div_iff hDz0]
    calc (r2_denZ : ℚ) * ((D_w / D_z : ℤ) : ℚ) * (D_z : ℚ)
        = (((D_z * (D_w / D_z)) : ℤ) : ℚ) * (r2_denZ : ℚ) := by push_cast; ring
      _ = (D_w : ℚ) * (r2_denZ : ℚ) := by rw [hDw]
  unfold zInt zq Aq
  rw [dotZ_eq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    push_cast
    rw [hscale]
    field_simp
  · simp only [if_neg hij]
    push_cast
    rw [hscale]
    field_simp

def scaleQ (S : ℤ) (q : ℚ) : Option ℤ :=
  if q.num == 0 then some 0
  else if q.den == 1 then some (q.num * S)
  else
    let d : ℤ := q.den
    if S % d == 0 then some (q.num * (S / d)) else none

theorem scaleQ_sound {S : ℤ} {q : ℚ} {m : ℤ} (h : scaleQ S q = some m) :
    (m : ℚ) = q * (S : ℚ) := by
  unfold scaleQ at h
  by_cases h0 : (q.num == 0) = true
  · rw [if_pos h0] at h
    injection h with hm; subst hm
    have hq0 : q = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp h0)
    simp [hq0]
  · rw [if_neg h0] at h
    by_cases h1 : (q.den == 1) = true
    · rw [if_pos h1] at h
      injection h with hm; subst hm
      have hd1 : q.den = 1 := beq_iff_eq.mp h1
      have hq : (q.num : ℚ) = q := by
        have hnd := Rat.num_div_den q
        rw [hd1] at hnd
        simpa using hnd
      push_cast; rw [hq]
    · rw [if_neg h1] at h
      dsimp only at h
      split_ifs at h with hmod
      injection h with hm; subst hm
      have hmod' : S % (q.den : ℤ) = 0 := beq_iff_eq.mp hmod
      have hdvd : (q.den : ℤ) * (S / (q.den : ℤ)) = S :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod')
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      apply mul_right_cancel₀ hden0
      have hqnum : q * (q.den : ℚ) = (q.num : ℚ) := by
        have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [hnd]
          _ = (q.num : ℚ) := div_mul_cancel₀ _ hden0
      calc (((q.num * (S / (q.den : ℤ)) : ℤ) : ℚ)) * (q.den : ℚ)
          = (q.num : ℚ) * (((q.den : ℤ) * (S / (q.den : ℤ)) : ℤ) : ℚ) := by push_cast; ring
        _ = (q.num : ℚ) * (S : ℚ) := by rw [hdvd]
        _ = (q * (S : ℚ)) * (q.den : ℚ) := by rw [← hqnum]; ring

def coeffQ : Row → ℕ → ℚ
  | [], _ => 0
  | (c, v) :: rest, k => (if c = k then v else 0) + coeffQ rest k

def coeffZ : RowZ → ℕ → ℤ
  | [], _ => 0
  | (c, v) :: rest, k => (if c = k then v else 0) + coeffZ rest k

theorem coeffZ_append : ∀ (a b : RowZ) (k : ℕ), coeffZ (a ++ b) k = coeffZ a k + coeffZ b k
  | [], b, k => by simp [coeffZ]
  | (c, v) :: as, b, k => by simp only [List.cons_append, coeffZ, coeffZ_append as b k]; ring

theorem coeffZ_reverseAux : ∀ (a b : RowZ) (k : ℕ),
    coeffZ (List.reverseAux a b) k = coeffZ a k + coeffZ b k
  | [], b, k => by simp [List.reverseAux, coeffZ]
  | (c, v) :: as, b, k => by
      simp only [List.reverseAux, coeffZ_reverseAux as ((c, v) :: b) k, coeffZ]
      ring

theorem coeffZ_reverse (a : RowZ) (k : ℕ) : coeffZ a.reverse k = coeffZ a k := by
  change coeffZ (List.reverseAux a []) k = coeffZ a k
  rw [coeffZ_reverseAux, coeffZ, add_zero]

def withStrictNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn n (k 0) (fun m => k (Nat.succ m))

theorem withStrictNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) : withStrictNat n k = k n := by
  cases n <;> rfl

def withStrictInt {α : Type*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => withStrictNat n (fun n' => k (Int.ofNat n'))
  | Int.negSucc n => withStrictNat n (fun n' => k (Int.negSucc n'))

theorem withStrictInt_eq {α : Type*} (z : ℤ) (k : ℤ → α) : withStrictInt z k = k z := by
  cases z <;> simp [withStrictInt, withStrictNat_eq]

def scaleMulRowAux (S z : ℤ) : Row → RowZ → Option RowZ
  | [], acc => some acc.reverse
  | (c, v) :: rest, acc =>
      match scaleQ S v with
      | none => none
      | some m =>
          withStrictInt (z * m) fun mz =>
            if mz == 0 then scaleMulRowAux S z rest acc
            else scaleMulRowAux S z rest ((c, mz) :: acc)

def scaleMulRow (S z : ℤ) (r : Row) : Option RowZ :=
  if z == 0 then some [] else scaleMulRowAux S z r []

theorem scaleMulRowAux_sound (S z : ℤ) (zQ : ℚ) (S_z : ℤ) (hz : (z : ℚ) = zQ * (S_z : ℚ)) :
    ∀ (r : Row) (acc rz : RowZ), scaleMulRowAux S z r acc = some rz →
    ∀ k : ℕ, (coeffZ rz k : ℚ) = (coeffZ acc k : ℚ) + zQ * coeffQ r k * ((S_z * S : ℤ) : ℚ)
  | [], acc, rz, h, k => by
      simp only [scaleMulRowAux, Option.some.injEq] at h
      subst h
      simp [coeffZ_reverse, coeffQ]
  | (c, v) :: rest, acc, rz, h, k => by
      simp only [scaleMulRowAux] at h
      cases hs : scaleQ S v with
      | none => simp [hs] at h
      | some m =>
          rw [hs] at h
          dsimp only at h
          rw [withStrictInt_eq] at h
          have hm : (m : ℚ) = v * (S : ℚ) := scaleQ_sound hs
          have hterm : (((if c = k then z * m else 0) : ℤ) : ℚ) =
              zQ * (if c = k then v else 0) * ((S_z * S : ℤ) : ℚ) := by
            by_cases hck : c = k
            · simp only [if_pos hck]; push_cast; rw [hz, hm]; ring
            · simp [if_neg hck]
          split_ifs at h with hmz
          · have hmz0 : z * m = 0 := beq_iff_eq.mp hmz
            rw [scaleMulRowAux_sound S z zQ S_z hz rest acc rz h k]
            have hterm0 : zQ * (if c = k then v else 0) * ((S_z * S : ℤ) : ℚ) = 0 := by
              rw [← hterm, hmz0]; simp
            simp only [coeffQ]
            linear_combination -hterm0
          · rw [scaleMulRowAux_sound S z zQ S_z hz rest ((c, z * m) :: acc) rz h k]
            simp only [coeffZ, coeffQ, Int.cast_add]
            rw [hterm]
            ring

theorem scaleMulRow_sound {S z : ℤ} {zQ : ℚ} {S_z : ℤ} (hz : (z : ℚ) = zQ * (S_z : ℚ))
    {r : Row} {rz : RowZ} (h : scaleMulRow S z r = some rz) (k : ℕ) :
    (coeffZ rz k : ℚ) = zQ * coeffQ r k * ((S_z * S : ℤ) : ℚ) := by
  unfold scaleMulRow at h
  split_ifs at h with hz0
  · injection h with hrz; subst hrz
    have hz0' : z = 0 := beq_iff_eq.mp hz0
    rw [hz0'] at hz
    simp only [coeffZ, Int.cast_zero] at hz ⊢
    calc (0 : ℚ) = (zQ * (S_z : ℚ)) * coeffQ r k * (S : ℚ) := by rw [← hz]; ring
      _ = zQ * coeffQ r k * ((S_z * S : ℤ) : ℚ) := by push_cast; ring
  · have := scaleMulRowAux_sound S z zQ S_z hz r [] rz h k
    simpa [coeffZ] using this

/-! ### Balanced Binary Pairwise Sparse Row Merge -/

def mergeRowZStep (ca : ℕ) (va : ℤ) (as : RowZ) (recAs : RowZ → RowZ → RowZ) : RowZ → RowZ → RowZ
  | [], acc => List.reverseAux acc ((ca, va) :: as)
  | (cb, vb) :: bs, acc =>
      if Nat.blt ca cb then
        recAs ((cb, vb) :: bs) ((ca, va) :: acc)
      else if Nat.beq ca cb then
        withStrictInt (va + vb) fun s =>
          if s == 0 then recAs bs acc
          else recAs bs ((ca, s) :: acc)
      else
        mergeRowZStep ca va as recAs bs ((cb, vb) :: acc)

def mergeRowZAux : RowZ → RowZ → RowZ → RowZ
  | [], b, acc => List.reverseAux acc b
  | (ca, va) :: as, b, acc => mergeRowZStep ca va as (mergeRowZAux as) b acc

def mergeRowZ (a b : RowZ) : RowZ := mergeRowZAux a b []

theorem coeffZ_mergeRowZAux : ∀ (a b acc : RowZ) (k : ℕ),
    coeffZ (mergeRowZAux a b acc) k = coeffZ acc k + coeffZ a k + coeffZ b k := by
  intro a
  induction a with
  | nil =>
    intro b acc k
    simp only [mergeRowZAux, coeffZ_reverseAux, coeffZ]; ring
  | cons ea as iha =>
    obtain ⟨ca, va⟩ := ea
    intro b
    induction b with
    | nil =>
      intro acc k
      simp only [mergeRowZAux, mergeRowZStep, coeffZ_reverseAux, coeffZ]; ring
    | cons eb bs ihb =>
      obtain ⟨cb, vb⟩ := eb
      intro acc k
      simp only [mergeRowZAux, mergeRowZStep]
      by_cases hlt : Nat.blt ca cb = true
      · rw [if_pos hlt, iha ((cb, vb) :: bs) ((ca, va) :: acc) k]
        simp only [coeffZ]; ring
      · rw [if_neg hlt]
        by_cases heq : Nat.beq ca cb = true
        · rw [if_pos heq, withStrictInt_eq]
          have hcab : ca = cb := Nat.eq_of_beq_eq_true heq
          subst hcab
          have hcomb : (if ca = k then va + vb else 0) =
              (if ca = k then va else 0) + (if ca = k then vb else 0) := by
            by_cases h : ca = k <;> simp [h]
          split_ifs with hs0
          · have hs : va + vb = 0 := beq_iff_eq.mp hs0
            rw [iha bs acc k]
            simp only [coeffZ]
            have : (if ca = k then va else 0) + (if ca = k then vb else 0) = 0 := by
              rw [← hcomb, hs, ite_self]
            linarith
          · rw [iha bs ((ca, va + vb) :: acc) k]
            simp only [coeffZ, hcomb]; ring
        · rw [if_neg heq]
          change coeffZ (mergeRowZAux ((ca, va) :: as) bs ((cb, vb) :: acc)) k = _
          rw [ihb ((cb, vb) :: acc) k]
          simp only [coeffZ]; ring

theorem coeffZ_mergeRowZ (a b : RowZ) (k : ℕ) :
    coeffZ (mergeRowZ a b) k = coeffZ a k + coeffZ b k := by
  unfold mergeRowZ; rw [coeffZ_mergeRowZAux]; simp [coeffZ]

def mergePairsZ : List RowZ → List RowZ → List RowZ
  | [], acc => acc.reverse
  | [r], acc => (r :: acc).reverse
  | r1 :: r2 :: rest, acc => mergePairsZ rest (mergeRowZ r1 r2 :: acc)

theorem coeffZ_mergePairsZ : ∀ (rs acc : List RowZ) (k : ℕ),
    ((mergePairsZ rs acc).map (fun r => coeffZ r k)).sum =
      (acc.map (fun r => coeffZ r k)).sum + (rs.map (fun r => coeffZ r k)).sum
  | [], acc, k => by simp [mergePairsZ]
  | [r], acc, k => by simp [mergePairsZ]
  | r1 :: r2 :: rest, acc, k => by
      simp only [mergePairsZ, coeffZ_mergePairsZ rest (mergeRowZ r1 r2 :: acc) k,
        List.map_cons, List.sum_cons, coeffZ_mergeRowZ]
      ring

theorem coeffZ_foldl_merge : ∀ (rs : List RowZ) (r : RowZ) (k : ℕ),
    coeffZ (rs.foldl mergeRowZ r) k = coeffZ r k + (rs.map (fun x => coeffZ x k)).sum
  | [], r, k => by simp
  | x :: rs, r, k => by
      simp only [List.foldl_cons, coeffZ_foldl_merge rs (mergeRowZ r x) k,
        coeffZ_mergeRowZ, List.map_cons, List.sum_cons]
      ring

def mergeAllZ : ℕ → List RowZ → RowZ
  | _, [] => []
  | _, [r] => r
  | 0, r :: rs => rs.foldl mergeRowZ r
  | fuel + 1, rs => mergeAllZ fuel (mergePairsZ rs [])

theorem coeffZ_mergeAllZ : ∀ (fuel : ℕ) (rs : List RowZ) (k : ℕ),
    coeffZ (mergeAllZ fuel rs) k = (rs.map (fun r => coeffZ r k)).sum
  | _, [], _ => by simp [mergeAllZ, coeffZ]
  | _, [r], _ => by simp [mergeAllZ]
  | 0, r1 :: r2 :: rest, k => by
      show coeffZ ((r2 :: rest).foldl mergeRowZ r1) k = _
      rw [coeffZ_foldl_merge]
      simp
  | fuel + 1, r1 :: r2 :: rest, k => by
      show coeffZ (mergeAllZ fuel (mergePairsZ (r1 :: r2 :: rest) [])) k = _
      rw [coeffZ_mergeAllZ fuel, coeffZ_mergePairsZ]; simp

def scaleRowZAux (mul : ℤ) : RowZ → RowZ → RowZ
  | [], acc => acc.reverse
  | (c, v) :: rest, acc =>
      withStrictNat c fun c' =>
        withStrictInt (mul * v) fun mv => scaleRowZAux mul rest ((c', mv) :: acc)

theorem scaleRowZAux_eq (mul : ℤ) : ∀ (r acc : RowZ),
    scaleRowZAux mul r acc = acc.reverse ++ r.map (fun e => (e.1, mul * e.2))
  | [], acc => by simp [scaleRowZAux]
  | (c, v) :: rest, acc => by
      simp [scaleRowZAux, withStrictNat_eq, withStrictInt_eq, scaleRowZAux_eq mul rest ((c, mul * v) :: acc)]

def scaleRowZ (mul : ℤ) (r : RowZ) : RowZ :=
  if mul == 1 then r
  else if mul == 0 then []
  else scaleRowZAux mul r []

theorem coeffZ_scaleRowZ (mul : ℤ) : ∀ (r : RowZ) (k : ℕ),
    coeffZ (scaleRowZ mul r) k = mul * coeffZ r k
  | r, k => by
      unfold scaleRowZ
      by_cases h1 : (mul == 1) = true
      · rw [if_pos h1]; have := beq_iff_eq.mp h1; subst this; ring
      · rw [if_neg h1]
        by_cases h0 : (mul == 0) = true
        · rw [if_pos h0]; have := beq_iff_eq.mp h0; subst this; simp [coeffZ]
        · rw [if_neg h0, scaleRowZAux_eq, List.reverse_nil, List.nil_append]
          induction r with
          | nil => simp [coeffZ]
          | cons e rest ih =>
              obtain ⟨c, v⟩ := e
              simp only [List.map_cons, coeffZ, ih]
              by_cases hc : c = k
              · simp [hc]; ring
              · simp [hc]

/-! ### Admissibility Without `ℚ` Arithmetic & `addRow`/`foldCo`/`coL` Coefficient Specs -/

def admCols : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | _ :: _, _, 0 => false
  | c :: rest, i, rem + 1 =>
      if c = i then admCols rest (i + 1) rem
      else if i < c then admCols (c :: rest) (i + 1) rem
      else false

theorem admCols_eq_admW : ∀ (l : List ℚ) (cols : List ℕ) (vals : List ℚ) (i : ℕ),
    cols.length = vals.length →
    admCols cols i l.length = admW (cols.zip vals) i l
  | l, [], [], _, _ => by cases l <;> simp [admCols, admW]
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | [], c :: cs, v :: vs, i, _ => rfl
  | x :: l, c :: cs, v :: vs, i, h => by
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.length_cons, admCols, List.zip_cons_cons, admW]
      by_cases h1 : c = i
      · simp only [if_pos h1]; exact admCols_eq_admW l cs vs (i + 1) h
      · simp only [if_neg h1]
        by_cases h2 : i < c
        · simp only [if_pos h2]
          exact admCols_eq_admW l (c :: cs) (v :: vs) (i + 1) (by simp [h])
        · simp only [if_neg h2]

def blkRowsAdm (b : PB) : Bool :=
  (List.range b.n).all (fun j => (List.range (j + 1)).all (fun i => adm (prow b i j) 0 b.cols.length))

theorem blkRowsAdm_eq_allAdm (b : PB) : blkRowsAdm b = allAdm (pairs b) b.cols.length := by
  unfold blkRowsAdm allAdm pairs
  rw [List.all_flatMap]
  apply congrArg (List.all (List.range b.n))
  funext j
  rw [List.all_map]
  rfl

theorem adm_ge : ∀ (r : Row) (i len : ℕ), adm r i len = true → ∀ e ∈ r, i ≤ e.1
  | [], _, _, _, _, he => by simp at he
  | (c, v) :: rest, i, len, h, e, he => by
      simp only [adm, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp he with rfl | hmem
      · exact h.1.1
      · have := adm_ge rest (c + 1) (i + len - (c + 1)) h.2 e hmem
        omega

theorem coeffQ_eq_zero_of_gt : ∀ (r : Row) (k : ℕ), (∀ e ∈ r, k < e.1) → coeffQ r k = 0
  | [], _, _ => rfl
  | (c, v) :: rest, k, h => by
      have hc : k < c := h (c, v) (List.mem_cons_self ..)
      have hne : c ≠ k := by omega
      simp only [coeffQ, if_neg hne, zero_add]
      exact coeffQ_eq_zero_of_gt rest k (fun e he => h e (List.mem_cons_of_mem _ he))

theorem addRow_getD : ∀ (co : List ℚ) (i : ℕ) (z : ℚ) (row : Row),
    adm row i co.length = true →
    ∀ j < co.length, (addRow co i z row).getD j 0 = co.getD j 0 + z * coeffQ row (i + j)
  | [], _, _, _, _, j, hj => by simp at hj
  | c :: cs, i, z, [], _, j, _ => by simp [addRow, coeffQ]
  | c :: cs, i, z, (c', v) :: rest, h, j, hj => by
      simp only [adm, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      by_cases hc : c' = i
      · subst hc
        have hr : adm rest (c' + 1) cs.length = true := by
          rwa [show c' + (cs.length + 1) - (c' + 1) = cs.length by omega] at h3
        simp only [addRow, ↓reduceIte]
        cases j with
        | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero, coeffQ, ↓reduceIte]
            rw [coeffQ_eq_zero_of_gt rest c' (fun e he => by have := adm_ge _ _ _ hr e he; omega)]
            ring
        | succ j' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
            simp only [List.getD_cons_succ, addRow_getD cs (c' + 1) z rest hr j' hj, coeffQ]
            have hne : c' ≠ c' + (j' + 1) := by omega
            rw [if_neg hne, zero_add, show c' + 1 + j' = c' + (j' + 1) by omega]
      · have hr : adm ((c', v) :: rest) (i + 1) cs.length = true := by
          simp only [adm, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rwa [show i + 1 + cs.length - (c' + 1) = i + (cs.length + 1) - (c' + 1) by omega]
        simp only [addRow, if_neg hc]
        cases j with
        | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero]
            rw [coeffQ_eq_zero_of_gt ((c', v) :: rest) i (fun e he => by have := adm_ge _ _ _ hr e he; omega)]
            ring
        | succ j' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
            simp only [List.getD_cons_succ, addRow_getD cs (i + 1) z ((c', v) :: rest) hr j' hj,
              show i + 1 + j' = i + (j' + 1) by omega]

theorem foldCo_getD : ∀ (ps : List (ℚ × Row)) (co : List ℚ),
    allAdm ps co.length = true →
    ∀ k < co.length, (foldCo ps co).getD k 0 = co.getD k 0 + (ps.map (fun p => p.1 * coeffQ p.2 k)).sum
  | [], co, _, k, _ => by simp [foldCo]
  | p :: ps, co, h, k, hk => by
      simp only [allAdm, List.all_cons, Bool.and_eq_true] at h
      have h2 : allAdm ps (addRow co 0 p.1 p.2).length = true := by rw [addRow_length]; exact h.2
      show (foldCo ps (addRow co 0 p.1 p.2)).getD k 0 = _
      rw [foldCo_getD ps (addRow co 0 p.1 p.2) h2 k (by rw [addRow_length]; exact hk),
        addRow_getD co 0 p.1 p.2 h.1 k hk, Nat.zero_add, List.map_cons, List.sum_cons]
      ring

theorem coL_length_getD (m : ℕ) : ∀ (bs : List PB) (base : List ℚ),
    base.length = m →
    (∀ b ∈ bs, adm (blkRow b) 0 m = true) →
    (coL bs base).length = m ∧
    ∀ g < m, (coL bs base).getD g 0 = base.getD g 0 + (bs.map (fun b => coeffQ (blkRow b) g)).sum
  | [], base, hb, _ => ⟨hb, fun g _ => by simp [coL]⟩
  | b :: bs, base, hb, ha => by
      obtain ⟨h1, h2⟩ := coL_length_getD m bs base hb (fun b' hb' => ha b' (List.mem_cons_of_mem _ hb'))
      have hbR : adm (blkRow b) 0 (coL bs base).length = true := by
        rw [h1]; exact ha b (List.mem_cons_self ..)
      have hc : coL (b :: bs) base = addRow (coL bs base) 0 1 (blkRow b) := rfl
      rw [hc]
      refine ⟨by rw [addRow_length, h1], fun g hg => ?_⟩
      rw [addRow_getD (coL bs base) 0 1 (blkRow b) hbR g (by rw [h1]; exact hg),
        h2 g hg, Nat.zero_add, List.map_cons, List.sum_cons]
      ring

/-! ### Block Local-to-Global Column Relabeling & Block Sum in `ℤ` -/

def zipColSum {α : Type*} [AddZeroClass α] (f : ℕ → α) : List ℕ → ℕ → ℕ → α
  | [], _, _ => 0
  | gcol :: gcols, idx, g => (if gcol = g then f idx else 0) + zipColSum f gcols (idx + 1) g

theorem coeffQ_zip : ∀ (cols : List ℕ) (vals : List ℚ) (g : ℕ),
    cols.length = vals.length →
    coeffQ (cols.zip vals) g = zipColSum (fun k => vals.getD k 0) cols 0 g
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: cs, v :: vs, g, h => by
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.zip_cons_cons, coeffQ, coeffQ_zip cs vs g h, zipColSum, List.getD_cons_zero]
      congr 1
      have hsh : ∀ (l : List ℕ) (idx : ℕ),
          zipColSum (fun k => vs.getD k 0) l idx g =
            zipColSum (fun k => (v :: vs).getD k 0) l (idx + 1) g := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons gc gcs ih =>
            intro idx
            simp only [zipColSum, List.getD_cons_succ, ih (idx + 1)]
      exact hsh cs 0

def relabelWalkAux : List ℕ → ℕ → RowZ → RowZ → Option RowZ
  | _, _, [], acc => some acc.reverse
  | [], _, _ :: _, _ => none
  | gcol :: gcols, idx, (c, v) :: rest, acc =>
      if c = idx then relabelWalkAux gcols (idx + 1) rest ((gcol, v) :: acc)
      else if idx < c then relabelWalkAux gcols (idx + 1) ((c, v) :: rest) acc
      else none

theorem relabelWalkAux_ge : ∀ (cols : List ℕ) (idx : ℕ) (rz acc out : RowZ),
    relabelWalkAux cols idx rz acc = some out → ∀ e ∈ rz, idx ≤ e.1
  | _, _, [], _, _, _, _, he => by simp at he
  | [], _, _ :: _, _, _, h, _, _ => by simp [relabelWalkAux] at h
  | gcol :: gcols, idx, (c, v) :: rest, acc, out, h, e, he => by
      simp only [relabelWalkAux] at h
      by_cases h1 : c = idx
      · rw [if_pos h1] at h
        rcases List.mem_cons.mp he with rfl | hmem
        · omega
        · have := relabelWalkAux_ge gcols (idx + 1) rest _ out h e hmem
          omega
      · rw [if_neg h1] at h
        by_cases h2 : idx < c
        · rw [if_pos h2] at h
          have := relabelWalkAux_ge gcols (idx + 1) ((c, v) :: rest) acc out h e he
          omega
        · rw [if_neg h2] at h; simp at h

theorem coeffZ_eq_zero_of_gt : ∀ (r : RowZ) (k : ℕ), (∀ e ∈ r, k < e.1) → coeffZ r k = 0
  | [], _, _ => rfl
  | (c, v) :: rest, k, h => by
      have hc : k < c := h (c, v) (List.mem_cons_self ..)
      have hne : c ≠ k := by omega
      simp only [coeffZ, if_neg hne, zero_add]
      exact coeffZ_eq_zero_of_gt rest k (fun e he => h e (List.mem_cons_of_mem _ he))

theorem relabelWalkAux_sum : ∀ (cols : List ℕ) (idx : ℕ) (rz acc out : RowZ),
    relabelWalkAux cols idx rz acc = some out →
    ∀ g : ℕ, coeffZ out g = coeffZ acc g + zipColSum (coeffZ rz) cols idx g
  | [], idx, [], acc, out, h, g => by
      simp only [relabelWalkAux, Option.some.injEq] at h; subst h
      simp [coeffZ_reverse, zipColSum]
  | gcol :: gcols, idx, [], acc, out, h, g => by
      simp only [relabelWalkAux, Option.some.injEq] at h; subst h
      have hz : ∀ (l : List ℕ) (i : ℕ), zipColSum (coeffZ []) l i g = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons gc gcs ih =>
            intro i
            simp only [zipColSum, ih (i + 1)]
            simp [coeffZ]
      simp [coeffZ_reverse, hz]
  | [], _, _ :: _, _, _, h, _ => by simp [relabelWalkAux] at h
  | gcol :: gcols, idx, (c, v) :: rest, acc, out, h, g => by
      simp only [relabelWalkAux] at h
      by_cases h1 : c = idx
      · subst h1
        rw [if_pos rfl] at h
        have hge := relabelWalkAux_ge gcols (c + 1) rest ((gcol, v) :: acc) out h
        have hrest0 : coeffZ rest c = 0 :=
          coeffZ_eq_zero_of_gt rest c (fun e he => by have := hge e he; omega)
        have hcong : ∀ (l : List ℕ) (i : ℕ), c < i →
            zipColSum (coeffZ rest) l i g = zipColSum (coeffZ ((c, v) :: rest)) l i g := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons gc gcs ih =>
              intro i hi
              have hne : c ≠ i := by omega
              simp only [zipColSum, coeffZ, if_neg hne, zero_add, ih (i + 1) (by omega)]
        rw [relabelWalkAux_sum gcols (c + 1) rest ((gcol, v) :: acc) out h g,
          hcong gcols (c + 1) (by omega)]
        simp only [zipColSum, coeffZ, ↓reduceIte, hrest0, add_zero]
        ring
      · rw [if_neg h1] at h
        by_cases h2 : idx < c
        · rw [if_pos h2] at h
          have hge := relabelWalkAux_ge gcols (idx + 1) ((c, v) :: rest) acc out h
          have hrz0 : coeffZ ((c, v) :: rest) idx = 0 :=
            coeffZ_eq_zero_of_gt ((c, v) :: rest) idx (fun e he => by have := hge e he; omega)
          rw [relabelWalkAux_sum gcols (idx + 1) ((c, v) :: rest) acc out h g]
          simp only [zipColSum, hrz0, ite_self, zero_add]
        · rw [if_neg h2] at h; simp at h

theorem zipColSum_scale (S : ℤ) (fz : ℕ → ℤ) (fq : ℕ → ℚ) :
    ∀ (cols : List ℕ) (idx g : ℕ),
    (∀ k < cols.length, (fz (idx + k) : ℚ) = fq (idx + k) * (S : ℚ)) →
    ((zipColSum fz cols idx g : ℤ) : ℚ) = zipColSum fq cols idx g * (S : ℚ)
  | [], _, _, _ => by simp [zipColSum]
  | gcol :: gcols, idx, g, h => by
      have h0 : (fz idx : ℚ) = fq idx * (S : ℚ) := by
        simpa using h 0 (by simp)
      have hrec := zipColSum_scale S fz fq gcols (idx + 1) g (fun k hk => by
        have := h (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
      simp only [zipColSum, Int.cast_add, hrec]
      by_cases hg : gcol = g
      · simp only [if_pos hg, h0]; ring
      · simp only [if_neg hg, Int.cast_zero, zero_add]

def collectBlockPairsAux (D_b mul_z : ℤ) (b : PB) : ℕ → ℕ → List RowZ → Option (List RowZ)
  | 0, _, acc => some acc.reverse
  | jRem + 1, j, acc =>
      let rec loopI : ℕ → ℕ → List RowZ → Option (List RowZ)
        | 0, _, accI => some accI
        | iRem + 1, i, accI =>
            match scaleMulRow D_b (zInt mul_z b i j) (prow b i j) with
            | none => none
            | some rz => loopI iRem (i + 1) (rz :: accI)
      match loopI (j + 1) 0 acc with
      | none => none
      | some acc' => collectBlockPairsAux D_b mul_z b jRem (j + 1) acc'

def evalBlockZ (D_w D_row D_b : ℤ) (b : PB) : Option RowZ :=
  if decide (0 < D_b) && (D_row % D_b == 0) then
    let mul_z := D_w / D_z
    let mul_b := D_row / D_b
    match collectBlockPairsAux D_b mul_z b b.n 0 [] with
    | none => none
    | some locRows =>
        let locSum := scaleRowZ mul_b (mergeAllZ 20 locRows)
        relabelWalkAux b.cols 0 locSum []
  else none

theorem loopI_sound {D_w D_b : ℤ} (hdiv : D_w % D_z = 0) (b : PB) (j : ℕ) :
    ∀ (iRem i : ℕ) (accI out : List RowZ),
    collectBlockPairsAux.loopI D_b (D_w / D_z) b j iRem i accI = some out →
    ∀ k : ℕ, ((out.map (fun r => coeffZ r k)).sum : ℚ) =
      ((accI.map (fun r => coeffZ r k)).sum : ℚ) +
        (((List.range iRem).map (fun d => zq b (i + d) j * coeffQ (prow b (i + d) j) k)).sum) *
          ((D_w * D_b : ℤ) : ℚ)
  | 0, i, accI, out, h, k => by
      simp only [collectBlockPairsAux.loopI, Option.some.injEq] at h; subst h
      simp
  | iRem + 1, i, accI, out, h, k => by
      simp only [collectBlockPairsAux.loopI] at h
      cases hs : scaleMulRow D_b (zInt (D_w / D_z) b i j) (prow b i j) with
      | none => simp [hs] at h
      | some rz =>
          rw [hs] at h
          dsimp only at h
          have hrz := scaleMulRow_sound (zInt_cast b i j hdiv) hs k
          rw [loopI_sound hdiv b j iRem (i + 1) (rz :: accI) out h k]
          simp only [List.map_cons, List.sum_cons, Int.cast_add, hrz]
          have hrg : ((List.range (iRem + 1)).map (fun d => zq b (i + d) j * coeffQ (prow b (i + d) j) k)).sum =
              zq b i j * coeffQ (prow b i j) k +
                ((List.range iRem).map (fun d => zq b (i + 1 + d) j * coeffQ (prow b (i + 1 + d) j) k)).sum := by
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero, List.map_map]
            congr 1; apply congrArg List.sum; apply List.map_congr_left
            intro d _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 d]
          rw [hrg]; ring

theorem collectBlockPairsAux_sound {D_w D_b : ℤ} (hdiv : D_w % D_z = 0) (b : PB) :
    ∀ (jRem j : ℕ) (acc out : List RowZ),
    collectBlockPairsAux D_b (D_w / D_z) b jRem j acc = some out →
    ∀ k : ℕ, ((out.map (fun r => coeffZ r k)).sum : ℚ) =
      ((acc.map (fun r => coeffZ r k)).sum : ℚ) +
        (((List.range jRem).flatMap (fun dj =>
          (List.range (j + dj + 1)).map (fun i => (zq b i (j + dj), prow b i (j + dj))))).map
            (fun p => p.1 * coeffQ p.2 k)).sum * ((D_w * D_b : ℤ) : ℚ)
  | 0, j, acc, out, h, k => by
      simp only [collectBlockPairsAux, Option.some.injEq] at h; subst h
      simp
  | jRem + 1, j, acc, out, h, k => by
      simp only [collectBlockPairsAux] at h
      cases hl : collectBlockPairsAux.loopI D_b (D_w / D_z) b j (j + 1) 0 acc with
      | none => simp [hl] at h
      | some acc' =>
          rw [hl] at h
          dsimp only at h
          have hI := loopI_sound hdiv b j (j + 1) 0 acc acc' hl k
          simp only [Nat.zero_add] at hI
          rw [collectBlockPairsAux_sound hdiv b jRem (j + 1) acc' out h k, hI]
          conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons, List.map_append, List.sum_append, Nat.add_zero]
          have hmap1 : (((List.range (j + 1)).map (fun i => (zq b i j, prow b i j))).map
              (fun p => p.1 * coeffQ p.2 k)).sum =
              ((List.range (j + 1)).map (fun d => zq b d j * coeffQ (prow b d j) k)).sum := by
            rw [List.map_map]; rfl
          have hmap2 : ((((List.range jRem).map (· + 1)).flatMap (fun dj =>
              (List.range (j + dj + 1)).map (fun i => (zq b i (j + dj), prow b i (j + dj))))).map
                (fun p => p.1 * coeffQ p.2 k)).sum =
              (((List.range jRem).flatMap (fun dj =>
              (List.range (j + 1 + dj + 1)).map (fun i => (zq b i (j + 1 + dj), prow b i (j + 1 + dj))))).map
                (fun p => p.1 * coeffQ p.2 k)).sum := by
            have hfn : (fun a => (List.range (j + (a + 1) + 1)).map (fun i => (zq b i (j + (a + 1)), prow b i (j + (a + 1))))) =
                (fun dj => (List.range (j + 1 + dj + 1)).map (fun i => (zq b i (j + 1 + dj), prow b i (j + 1 + dj)))) := by
              funext dj; simp [Nat.add_assoc, Nat.add_comm 1 dj]
            rw [List.flatMap_map, hfn]
          rw [hmap1, hmap2]; ring

theorem evalBlockZ_sound {D_w D_row D_b : ℤ} (hdiv : D_w % D_z = 0) (b : PB)
    (hadm : allAdm (pairs b) b.cols.length = true)
    {globZ : RowZ} (h : evalBlockZ D_w D_row D_b b = some globZ) (g : ℕ) :
    (coeffZ globZ g : ℚ) = coeffQ (blkRow b) g * ((D_w * D_row : ℤ) : ℚ) := by
  unfold evalBlockZ at h
  dsimp only at h
  split_ifs at h with hdb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdb
  have hDb_mul : D_b * (D_row / D_b) = D_row :=
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdb.2)
  cases hc : collectBlockPairsAux D_b (D_w / D_z) b b.n 0 [] with
  | none => simp [hc] at h
  | some locRows =>
      rw [hc] at h
      dsimp only at h
      set locSum := scaleRowZ (D_row / D_b) (mergeAllZ 20 locRows)
      have hwalk := relabelWalkAux_sum b.cols 0 locSum [] globZ h g
      simp only [coeffZ, zero_add] at hwalk
      rw [hwalk]
      have hlen : b.cols.length = (blkLoc b).length := by
        unfold blkLoc; rw [foldCo_length, List.length_replicate]
      unfold blkRow
      rw [coeffQ_zip b.cols (blkLoc b) g hlen]
      apply zipColSum_scale (D_w * D_row) (coeffZ locSum) (fun k => (blkLoc b).getD k 0) b.cols 0 g
      intro k hk
      simp only [Nat.zero_add]
      have hloc : (blkLoc b).getD k 0 = ((pairs b).map (fun p => p.1 * coeffQ p.2 k)).sum := by
        unfold blkLoc
        have hf := foldCo_getD (pairs b) (List.replicate b.cols.length 0)
          (by rw [List.length_replicate]; exact hadm) k (by rw [List.length_replicate]; exact hk)
        have hrep : (List.replicate b.cols.length (0 : ℚ)).getD k 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
        rw [hf, hrep, zero_add]
      have hcol := collectBlockPairsAux_sound hdiv b b.n 0 [] locRows hc k
      simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at hcol
      change _ = ((pairs b).map (fun p => p.1 * coeffQ p.2 k)).sum * ((D_w * D_b : ℤ) : ℚ) at hcol
      rw [show locSum = scaleRowZ (D_row / D_b) (mergeAllZ 20 locRows) from rfl,
        coeffZ_scaleRowZ, coeffZ_mergeAllZ, Int.cast_mul, hcol]
      rw [hloc]
      calc ((D_row / D_b : ℤ) : ℚ) *
              (((pairs b).map (fun p => p.1 * coeffQ p.2 k)).sum * ((D_w * D_b : ℤ) : ℚ))
          = ((pairs b).map (fun p => p.1 * coeffQ p.2 k)).sum *
              (((D_w * (D_b * (D_row / D_b)) : ℤ)) : ℚ) := by push_cast; ring
        _ = ((pairs b).map (fun p => p.1 * coeffQ p.2 k)).sum * ((D_w * D_row : ℤ) : ℚ) := by
              rw [hDb_mul]

def evalBlocksAux (D_w D_row : ℤ) : List PB → List ℤ → List RowZ → Option (List RowZ)
  | [], _, acc => some acc.reverse
  | b :: bs, dbs, acc =>
      let db := match dbs with | d :: _ => d | [] => D_row
      let dbs' := match dbs with | _ :: rest => rest | [] => []
      match evalBlockZ D_w D_row db b with
      | none => none
      | some rz => evalBlocksAux D_w D_row bs dbs' (rz :: acc)

theorem evalBlocksAux_sound {D_w D_row : ℤ} (hdiv : D_w % D_z = 0) :
    ∀ (bs : List PB) (dbs : List ℤ) (acc out : List RowZ),
    (∀ b ∈ bs, allAdm (pairs b) b.cols.length = true) →
    evalBlocksAux D_w D_row bs dbs acc = some out →
    ∀ g : ℕ, ((out.map (fun r => coeffZ r g)).sum : ℚ) =
      ((acc.map (fun r => coeffZ r g)).sum : ℚ) +
        (bs.map (fun b => coeffQ (blkRow b) g)).sum * ((D_w * D_row : ℤ) : ℚ)
  | [], _, acc, out, _, h, g => by
      simp only [evalBlocksAux, Option.some.injEq] at h; subst h; simp
  | b :: bs, dbs, acc, out, hadm, h, g => by
      simp only [evalBlocksAux] at h
      set db := match dbs with | d :: _ => d | [] => D_row
      set dbs' := match dbs with | _ :: rest => rest | [] => []
      cases hb : evalBlockZ D_w D_row db b with
      | none => simp [hb] at h
      | some rz =>
          rw [hb] at h
          dsimp only at h
          have hrz := evalBlockZ_sound hdiv b (hadm b (List.mem_cons_self ..)) hb g
          rw [evalBlocksAux_sound hdiv bs dbs' (rz :: acc) out
            (fun b' hb' => hadm b' (List.mem_cons_of_mem _ hb')) h g]
          simp only [List.map_cons, List.sum_cons, Int.cast_add, hrz]; ring

def evalNNAux (D_w D_row : ℤ) : List (ℚ × Row) → List RowZ → Option (List RowZ)
  | [], acc => some acc.reverse
  | (w, r) :: rest, acc =>
      match scaleQ D_w w with
      | none => none
      | some wZ =>
          match scaleMulRow D_row wZ r with
          | none => none
          | some rz => evalNNAux D_w D_row rest (rz :: acc)

theorem evalNNAux_sound (D_w D_row : ℤ) :
    ∀ (nn : List (ℚ × Row)) (acc out : List RowZ),
    evalNNAux D_w D_row nn acc = some out →
    ∀ g : ℕ, ((out.map (fun r => coeffZ r g)).sum : ℚ) =
      ((acc.map (fun r => coeffZ r g)).sum : ℚ) +
        (nn.map (fun p => p.1 * coeffQ p.2 g)).sum * ((D_w * D_row : ℤ) : ℚ)
  | [], acc, out, h, g => by
      simp only [evalNNAux, Option.some.injEq] at h; subst h; simp
  | (w, r) :: rest, acc, out, h, g => by
      simp only [evalNNAux] at h
      cases hw : scaleQ D_w w with
      | none => simp [hw] at h
      | some wZ =>
          rw [hw] at h
          dsimp only at h
          cases hr : scaleMulRow D_row wZ r with
          | none => simp [hr] at h
          | some rz =>
              rw [hr] at h
              dsimp only at h
              have hrz := scaleMulRow_sound (scaleQ_sound hw) hr g
              rw [evalNNAux_sound D_w D_row rest (rz :: acc) out h g]
              simp only [List.map_cons, List.sum_cons, Int.cast_add, hrz]; ring

/-! ### Final Pure-`ℤ` Objective & Box Residual Check (`tailOKZ`) -/

def popAtZ (idx : ℕ) : RowZ → Option (ℤ × RowZ)
  | [] => some (0, [])
  | (c, v) :: rest =>
      if c = idx then some (v, rest)
      else if idx < c then some (0, (c, v) :: rest)
      else none

def costWalkZ (D_tot D_lim : ℤ) : List ℚ → List ℚ → ℕ → RowZ → ℤ → Option ℤ
  | [], [], _, [], acc => some acc
  | o :: os, l :: ls, idx, rz, acc =>
      match popAtZ idx rz, scaleQ D_tot o, scaleQ D_lim l with
      | some (ckZ, rz'), some oZ, some lZ =>
          let diff : ℤ := Int.ofNat (oZ - ckZ).natAbs
          costWalkZ D_tot D_lim os ls (idx + 1) rz' (acc + diff * lZ)
      | _, _, _ => none
  | _, _, _, _, _ => none

theorem costWalkZ_ge (D_tot D_lim : ℤ) :
    ∀ (os ls : List ℚ) (idx : ℕ) (rz : RowZ) (acc totalZ : ℤ),
    costWalkZ D_tot D_lim os ls idx rz acc = some totalZ → ∀ e ∈ rz, idx ≤ e.1
  | [], [], _, [], _, _, _, _, he => by simp at he
  | [], [], _, _ :: _, _, _, h, _, _ => by simp [costWalkZ] at h
  | [], _ :: _, _, _, _, _, h, _, _ => by simp [costWalkZ] at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp [costWalkZ] at h
  | o :: os, l :: ls, idx, rz, acc, totalZ, h, e, he => by
      simp only [costWalkZ] at h
      cases hp : popAtZ idx rz with
      | none => simp [hp] at h
      | some pr =>
          obtain ⟨ckZ, rz'⟩ := pr
          rw [hp] at h
          cases ho : scaleQ D_tot o with
          | none => simp [ho] at h
          | some oZ =>
              rw [ho] at h
              cases hl : scaleQ D_lim l with
              | none => simp [hl] at h
              | some lZ =>
                  rw [hl] at h
                  dsimp only at h
                  have hge' := costWalkZ_ge D_tot D_lim os ls (idx + 1) rz' _ totalZ h
                  cases rz with
                  | nil => simp at he
                  | cons hd tl =>
                      obtain ⟨c, v⟩ := hd
                      simp only [popAtZ] at hp
                      by_cases h1 : c = idx
                      · rw [if_pos h1, Option.some.injEq] at hp
                        obtain ⟨_, rfl⟩ := Prod.mk.inj hp
                        rcases List.mem_cons.mp he with rfl | hmem
                        · omega
                        · have := hge' e hmem; omega
                      · rw [if_neg h1] at hp
                        by_cases h2 : idx < c
                        · rw [if_pos h2, Option.some.injEq] at hp
                          obtain ⟨_, rfl⟩ := Prod.mk.inj hp
                          have := hge' e he; omega
                        · rw [if_neg h2] at hp; simp at hp

theorem popAtZ_spec {idx : ℕ} {rz rz' : RowZ} {ckZ : ℤ}
    (hp : popAtZ idx rz = some (ckZ, rz'))
    (hge' : ∀ e ∈ rz', idx + 1 ≤ e.1) :
    ckZ = coeffZ rz idx ∧ ∀ k, idx + 1 ≤ k → coeffZ rz' k = coeffZ rz k := by
  cases rz with
  | nil =>
      simp only [popAtZ, Option.some.injEq] at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨by simp [coeffZ], fun _ _ => rfl⟩
  | cons hd tl =>
      obtain ⟨c, v⟩ := hd
      simp only [popAtZ] at hp
      by_cases h1 : c = idx
      · subst h1
        rw [if_pos rfl, Option.some.injEq] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have h0 : coeffZ tl c = 0 :=
          coeffZ_eq_zero_of_gt tl c (fun e he => by have := hge' e he; omega)
        refine ⟨by simp [coeffZ, h0], fun k hk => ?_⟩
        have hne : c ≠ k := by omega
        simp [coeffZ, if_neg hne]
      · rw [if_neg h1] at hp
        by_cases h2 : idx < c
        · rw [if_pos h2, Option.some.injEq] at hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          have h0 : coeffZ ((c, v) :: tl) idx = 0 :=
            coeffZ_eq_zero_of_gt ((c, v) :: tl) idx (fun e he => by have := hge' e he; omega)
          exact ⟨h0.symm, fun _ _ => rfl⟩
        · rw [if_neg h2] at hp; simp at hp

theorem natAbs_sub_cast {S aZ bZ : ℤ} {a b : ℚ} (hS : 0 < S)
    (ha : (aZ : ℚ) = a * (S : ℚ)) (hb : (bZ : ℚ) = b * (S : ℚ)) :
    ((Int.ofNat (aZ - bZ).natAbs : ℤ) : ℚ) = |a - b| * (S : ℚ) := by
  have hS0 : (0 : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS.le
  have habs : |(S : ℚ)| = (S : ℚ) := abs_of_nonneg hS0
  rw [show Int.ofNat (aZ - bZ).natAbs = ((aZ - bZ).natAbs : ℤ) from rfl, Int.natCast_natAbs,
    Int.cast_abs, Int.cast_sub, ha, hb, ← sub_mul, abs_mul, habs]

theorem costWalkZ_sound {D_tot D_lim : ℤ} (hD : 0 < D_tot) :
    ∀ (os cs ls : List ℚ) (idx : ℕ) (rz : RowZ) (acc totalZ : ℤ),
    os.length = cs.length →
    (∀ j < os.length, ((coeffZ rz (idx + j) : ℤ) : ℚ) = cs.getD j 0 * (D_tot : ℚ)) →
    costWalkZ D_tot D_lim os ls idx rz acc = some totalZ →
    (totalZ : ℚ) = (acc : ℚ) + costL os cs ls * ((D_tot * D_lim : ℤ) : ℚ)
  | [], [], [], _, [], acc, totalZ, _, _, h => by
      simp only [costWalkZ, Option.some.injEq] at h; subst h; simp [costL]
  | [], [], [], _, _ :: _, _, _, _, _, h => by simp [costWalkZ] at h
  | [], [], _ :: _, _, _, _, _, _, _, h => by simp [costWalkZ] at h
  | [], _ :: _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h => by simp [costWalkZ] at h
  | o :: os, ck :: cs, l :: ls, idx, rz, acc, totalZ, hlen, hco, h => by
      simp only [List.length_cons, add_left_inj] at hlen
      simp only [costWalkZ] at h
      cases hp : popAtZ idx rz with
      | none => simp [hp] at h
      | some pr =>
          obtain ⟨ckZ, rz'⟩ := pr
          rw [hp] at h
          cases ho : scaleQ D_tot o with
          | none => simp [ho] at h
          | some oZ =>
              rw [ho] at h
              cases hl : scaleQ D_lim l with
              | none => simp [hl] at h
              | some lZ =>
                  rw [hl] at h
                  dsimp only at h
                  have hge' := costWalkZ_ge D_tot D_lim os ls (idx + 1) rz' _ totalZ h
                  obtain ⟨hck_eq, hrest_eq⟩ := popAtZ_spec hp hge'
                  have hckQ : (ckZ : ℚ) = ck * (D_tot : ℚ) := by
                    rw [hck_eq]; simpa using hco 0 (by simp)
                  have hoQ : (oZ : ℚ) = o * (D_tot : ℚ) := scaleQ_sound ho
                  have hlQ : (lZ : ℚ) = l * (D_lim : ℚ) := scaleQ_sound hl
                  have hdiff : ((Int.ofNat (oZ - ckZ).natAbs : ℤ) : ℚ) = |o - ck| * (D_tot : ℚ) :=
                    natAbs_sub_cast hD hoQ hckQ
                  have hco' : ∀ j < os.length,
                      ((coeffZ rz' (idx + 1 + j) : ℤ) : ℚ) = cs.getD j 0 * (D_tot : ℚ) := by
                    intro j hj
                    rw [hrest_eq (idx + 1 + j) (by omega)]
                    have := hco (j + 1) (by simp; omega)
                    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
                  rw [costWalkZ_sound hD os cs ls (idx + 1) rz' _ totalZ hlen hco' h]
                  simp only [costL]
                  push_cast
                  rw [hdiff, hlQ]
                  ring

def tailOKZ (D_tot D_lim : ℤ) (c : Cert) (coZ : RowZ) : Bool :=
  match popAtZ 0 coZ with
  | none => false
  | some (c0Z, rz1) =>
      match costWalkZ D_tot D_lim c.obj c.lim 1 rz1 0 with
      | none => false
      | some costZ =>
          decide (c.claim.num * (D_tot * D_lim) ≤ (-c0Z * D_lim - costZ) * (c.claim.den : ℤ))

def checkIntBlks (D_w D_row D_lim : ℤ) (D_blks : List ℤ) (c : Cert) : Bool :=
  if decide (0 < D_w) && decide (0 < D_row) && decide (0 < D_lim) && (D_w % D_z == 0) then
    let m := c.obj.length + 1
    c.psd.all shapeOK &&
    c.nn.all (fun p => decide (0 ≤ p.1)) &&
    c.psd.all (fun b => blkRowsAdm b && admCols b.cols 0 m) &&
    c.nn.all (fun p => admW p.2 0 (zl c)) &&
    lenEq c.lim c.obj &&
    match evalBlocksAux D_w D_row c.psd D_blks [], evalNNAux D_w D_row c.nn [] with
    | some psdRows, some nnRows =>
        let coZ := mergeAllZ 20 (psdRows ++ nnRows)
        tailOKZ (D_w * D_row) D_lim c coZ
    | _, _ => false
  else false

def checkInt (D_w D_row D_lim : ℤ) (c : Cert) : Bool :=
  checkIntBlks D_w D_row D_lim [] c

theorem check_of_checkIntBlks (D_w D_row D_lim : ℤ) (D_blks : List ℤ) (c : Cert)
    (h : checkIntBlks D_w D_row D_lim D_blks c = true) : check c = true := by
  unfold checkIntBlks at h
  split_ifs at h with hD
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hD
  obtain ⟨⟨⟨hDw, hDrow⟩, hDlim⟩, hdiv⟩ := hD
  have hDtot : 0 < D_w * D_row := mul_pos hDw hDrow
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hshape, hnn_pos⟩, hpsd_adm⟩, hnn_adm⟩, hleneq⟩, htailZ⟩ := h
  set m := c.obj.length + 1
  have hzl_len : (zl c).length = m := by rw [zl_eq, List.length_replicate]
  have hpsd_adm' : c.psd.all (fun b => allAdm (pairs b) b.cols.length && admW (blkRow b) 0 (zl c)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true] at hpsd_adm ⊢
    intro b hb
    obtain ⟨h1, h2⟩ := hpsd_adm b hb
    refine ⟨by rwa [← blkRowsAdm_eq_allAdm], ?_⟩
    have hblen : b.cols.length = (blkLoc b).length := by
      unfold blkLoc; rw [foldCo_length, List.length_replicate]
    unfold blkRow
    rw [← admCols_eq_admW (zl c) b.cols (blkLoc b) 0 hblen, hzl_len]
    exact h2
  unfold check
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hshape, hnn_pos⟩, hpsd_adm'⟩, hnn_adm⟩, hleneq⟩, ?_⟩
  cases hB : evalBlocksAux D_w D_row c.psd D_blks [] with
  | none => simp [hB] at htailZ
  | some psdRows =>
      rw [hB] at htailZ
      cases hN : evalNNAux D_w D_row c.nn [] with
      | none => simp [hN] at htailZ
      | some nnRows =>
          rw [hN] at htailZ
          dsimp only at htailZ
          set coZ := mergeAllZ 20 (psdRows ++ nnRows)
          have hpsd_adm_mem : ∀ b ∈ c.psd,
              allAdm (pairs b) b.cols.length = true ∧ admW (blkRow b) 0 (zl c) = true := by
            have hall := hpsd_adm'
            simp only [List.all_eq_true, Bool.and_eq_true] at hall
            exact hall
          have hhadm_pairs : ∀ b ∈ c.psd, allAdm (pairs b) b.cols.length = true :=
            fun b hb => (hpsd_adm_mem b hb).1
          have hhadm_blk : ∀ b ∈ c.psd, adm (blkRow b) 0 m = true := by
            intro b hb
            have := admW_adm _ _ _ (hpsd_adm_mem b hb).2
            rwa [hzl_len] at this
          have hbase_len : (foldCo c.nn (zl c)).length = m := by
            rw [foldCo_length, hzl_len]
          obtain ⟨hco_len, hco_get⟩ := coL_length_getD m c.psd (foldCo c.nn (zl c)) hbase_len hhadm_blk
          have hcoZ_spec : ∀ g < m, ((coeffZ coZ g : ℤ) : ℚ) = (coOf c).getD g 0 * ((D_w * D_row : ℤ) : ℚ) := by
            intro g hg
            have h1 := coeffZ_mergeAllZ 20 (psdRows ++ nnRows) g
            rw [List.map_append, List.sum_append] at h1
            have h2 := evalBlocksAux_sound hdiv c.psd D_blks [] psdRows hhadm_pairs hB g
            have h3 := evalNNAux_sound D_w D_row c.nn [] nnRows hN g
            simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at h2 h3
            have h4 := foldCo_getD c.nn (zl c) (by
              rw [hzl_len]; unfold allAdm; rw [List.all_eq_true]; intro p hp
              have := admW_adm _ _ _ (List.all_eq_true.mp hnn_adm p hp)
              rwa [hzl_len] at this) g (by rwa [hzl_len])
            have hzl0 : (zl c).getD g 0 = 0 := by
              rw [zl_eq, List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hg), List.getElem_replicate]
            rw [hzl0, zero_add] at h4
            unfold coOf
            rw [hco_get g hg, h4]
            calc ((coeffZ coZ g : ℤ) : ℚ)
                = ((psdRows.map (fun r => coeffZ r g)).sum : ℚ) +
                    ((nnRows.map (fun r => coeffZ r g)).sum : ℚ) := by exact_mod_cast h1
              _ = ((c.nn.map (fun p => p.1 * coeffQ p.2 g)).sum +
                    (c.psd.map (fun b => coeffQ (blkRow b) g)).sum) * ((D_w * D_row : ℤ) : ℚ) := by
                    rw [h2, h3]; ring
          unfold coOf at hcoZ_spec ⊢
          generalize hco_def : coL c.psd (foldCo c.nn (zl c)) = co at hco_len hcoZ_spec
          cases co with
          | nil => simp [m] at hco_len
          | cons c0 cs =>
              simp only [List.length_cons, m, add_left_inj] at hco_len
              unfold tailOKZ at htailZ
              cases hp0 : popAtZ 0 coZ with
              | none => simp [hp0] at htailZ
              | some pr0 =>
                  obtain ⟨c0Z, rz1⟩ := pr0
                  rw [hp0] at htailZ
                  dsimp only at htailZ
                  cases hcw : costWalkZ (D_w * D_row) D_lim c.obj c.lim 1 rz1 0 with
                  | none => simp [hcw] at htailZ
                  | some costZ =>
                      rw [hcw] at htailZ
                      dsimp only at htailZ
                      simp only [decide_eq_true_eq] at htailZ
                      have hge1 := costWalkZ_ge (D_w * D_row) D_lim c.obj c.lim 1 rz1 0 costZ hcw
                      obtain ⟨hc0_eq, hrz1_eq⟩ := popAtZ_spec hp0 hge1
                      have hc0Q : (c0Z : ℚ) = c0 * ((D_w * D_row : ℤ) : ℚ) := by
                        rw [hc0_eq]; simpa using hcoZ_spec 0 (by simp [m])
                      have hcsQ : ∀ j < c.obj.length,
                          ((coeffZ rz1 (1 + j) : ℤ) : ℚ) = cs.getD j 0 * ((D_w * D_row : ℤ) : ℚ) := by
                        intro j hj
                        rw [hrz1_eq (1 + j) (by omega)]
                        have := hcoZ_spec (j + 1) (by simp [m]; omega)
                        simpa [Nat.add_comm 1 j] using this
                      have hcostQ := costWalkZ_sound hDtot c.obj cs c.lim 1 rz1 0 costZ hco_len.symm hcsQ hcw
                      simp only [Int.cast_zero, zero_add] at hcostQ
                      unfold tailOK
                      dsimp only
                      rw [costC_eq, decide_eq_true_eq]
                      have hDL_pos : (0 : ℚ) < (((D_w * D_row) * D_lim : ℤ) : ℚ) := by
                        exact_mod_cast mul_pos hDtot hDlim
                      have hden_pos : (0 : ℚ) < ((c.claim.den : ℤ) : ℚ) := by
                        simp only [Int.cast_natCast, Nat.cast_pos]
                        exact Nat.pos_of_ne_zero c.claim.den_nz
                      have hineqQ : (c.claim.num : ℚ) * (((D_w * D_row) * D_lim : ℤ) : ℚ) ≤
                          (((-c0Z * D_lim - costZ) : ℤ) : ℚ) * ((c.claim.den : ℤ) : ℚ) := by
                        exact_mod_cast htailZ
                      have hrhs : (((-c0Z * D_lim - costZ) : ℤ) : ℚ) =
                          (-c0 - costL c.obj cs c.lim) * (((D_w * D_row) * D_lim : ℤ) : ℚ) := by
                        push_cast at hcostQ ⊢
                        rw [hc0Q, hcostQ]
                        push_cast; ring
                      rw [hrhs] at hineqQ
                      have hclaim_eq : c.claim = (c.claim.num : ℚ) / ((c.claim.den : ℤ) : ℚ) := by
                        simpa using (Rat.num_div_den c.claim).symm
                      rw [hclaim_eq, div_le_iff₀ hden_pos]
                      exact le_of_mul_le_mul_right (by linarith) hDL_pos

theorem check_of_checkInt (D_w D_row D_lim : ℤ) (c : Cert)
    (h : checkInt D_w D_row D_lim c = true) : check c = true :=
  check_of_checkIntBlks D_w D_row D_lim [] c h

end Thomson.DualCert

/-! ## 4. O(log N) Strict `ITree`, Algebraic `SC3.keys`, 1-Step `checkWSpecs`, and Pure-`ℤ` `checkSpecInt` -/

namespace Thomson.CapFast
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 1200000

def withStrictK3 {α : Type*} (p : K3) (k : K3 → α) : α :=
  withStrictNat p.1 fun a =>
    withStrictNat p.2.1 fun b =>
      withStrictNat p.2.2 fun c => k (a, b, c)

theorem withStrictK3_eq {α : Type*} (p : K3) (k : K3 → α) : withStrictK3 p k = k p := by
  obtain ⟨a, b, c⟩ := p
  simp [withStrictK3, withStrictNat_eq]

/-! ### 4.1 Zero-Precondition Binary Trie `ITree` with CPS `setStrict` -/

inductive ITree (α : Type) where
  | leaf
  | node (v : Option α) (l r : ITree α)

def ITree.getOpt {α : Type} : ITree α → ℕ → Option α
  | .leaf, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, n + 1 =>
      if n % 2 = 0 then l.getOpt (n / 2) else r.getOpt (n / 2)

def ITree.get {α : Type} (t : ITree α) (i : ℕ) (d : α) : α := (t.getOpt i).getD d

def ITree.setD {α : Type} : ℕ → ITree α → ℕ → α → ITree α
  | _, .leaf, 0, x => .node (some x) .leaf .leaf
  | _, .node _ l r, 0, x => .node (some x) l r
  | 0, t, _ + 1, _ => t
  | d + 1, .leaf, n + 1, x =>
      if n % 2 = 0 then .node none (ITree.setD d .leaf (n / 2) x) .leaf
      else .node none .leaf (ITree.setD d .leaf (n / 2) x)
  | d + 1, .node v l r, n + 1, x =>
      if n % 2 = 0 then .node v (ITree.setD d l (n / 2) x) r
      else .node v l (ITree.setD d r (n / 2) x)

def ITree.set {α : Type} (t : ITree α) (i : ℕ) (x : α) : ITree α :=
  ITree.setD i t i x

def ITree.setStrictD {α β : Type} : ℕ → ITree α → ℕ → α → (ITree α → β) → β
  | _, .leaf, 0, x, k => k (.node (some x) .leaf .leaf)
  | _, .node _ l r, 0, x, k => k (.node (some x) l r)
  | 0, t, _ + 1, _, k => k t
  | d + 1, .leaf, n + 1, x, k =>
      if n % 2 = 0 then ITree.setStrictD d .leaf (n / 2) x (fun l' => k (.node none l' .leaf))
      else ITree.setStrictD d .leaf (n / 2) x (fun r' => k (.node none .leaf r'))
  | d + 1, .node v l r, n + 1, x, k =>
      if n % 2 = 0 then ITree.setStrictD d l (n / 2) x (fun l' => k (.node v l' r))
      else ITree.setStrictD d r (n / 2) x (fun r' => k (.node v l r'))

def ITree.setStrict {α β : Type} (t : ITree α) (i : ℕ) (x : α) (k : ITree α → β) : β :=
  ITree.setStrictD i t i x k

theorem ITree.setStrictD_eq {α β : Type} (x : α) :
    ∀ (d : ℕ) (t : ITree α) (i : ℕ) (k : ITree α → β),
    ITree.setStrictD d t i x k = k (ITree.setD d t i x)
  | 0, t, 0, k => by cases t <;> rfl
  | 0, t, _ + 1, k => by cases t <;> rfl
  | d + 1, t, 0, k => by cases t <;> rfl
  | d + 1, t, n + 1, k => by
      cases t <;> unfold ITree.setStrictD ITree.setD <;> split_ifs <;>
        rw [ITree.setStrictD_eq x d]

theorem ITree.setStrict_eq {α β : Type} (x : α) (i : ℕ) (t : ITree α) (k : ITree α → β) :
    t.setStrict i x k = k (t.set i x) :=
  ITree.setStrictD_eq x i t i k

theorem ITree.getOpt_setD {α : Type} (x : α) :
    ∀ (d i j : ℕ) (t : ITree α), i ≤ d →
    (ITree.setD d t i x).getOpt j = if j = i then some x else t.getOpt j := by
  have hleaf : ∀ k, (ITree.leaf : ITree α).getOpt k = none := fun _ => rfl
  intro d
  induction d with
  | zero =>
    intro i j t hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases j <;> cases t <;> unfold ITree.setD ITree.getOpt <;> simp [hleaf]
  | succ d ih =>
    intro i j t hi
    cases i with
    | zero =>
      cases j <;> cases t <;> unfold ITree.setD ITree.getOpt <;> simp [hleaf]
    | succ n =>
      cases j with
      | zero =>
        rw [if_neg (by omega)]
        cases t <;> unfold ITree.setD <;> split_ifs <;> rfl
      | succ m =>
        cases t with
        | leaf =>
          unfold ITree.setD
          by_cases hn : n % 2 = 0
          · rw [if_pos hn]; unfold ITree.getOpt
            by_cases hm : m % 2 = 0
            · rw [if_pos hm, ih (n / 2) (m / 2) .leaf (by omega), hleaf]
              have hiff : (m + 1 = n + 1) ↔ (m / 2 = n / 2) := by omega
              by_cases hd : m / 2 = n / 2
              · rw [if_pos hd, if_pos (hiff.mpr hd)]
              · rw [if_neg hd, if_neg (mt hiff.mp hd)]
            · rw [if_neg hm, hleaf, if_neg (by omega)]
          · rw [if_neg hn]; unfold ITree.getOpt
            by_cases hm : m % 2 = 0
            · rw [if_pos hm, hleaf, if_neg (by omega)]
            · rw [if_neg hm, ih (n / 2) (m / 2) .leaf (by omega), hleaf]
              have hiff : (m + 1 = n + 1) ↔ (m / 2 = n / 2) := by omega
              by_cases hd : m / 2 = n / 2
              · rw [if_pos hd, if_pos (hiff.mpr hd)]
              · rw [if_neg hd, if_neg (mt hiff.mp hd)]
        | node v l r =>
          unfold ITree.setD
          by_cases hn : n % 2 = 0
          · rw [if_pos hn]; unfold ITree.getOpt
            by_cases hm : m % 2 = 0
            · rw [if_pos hm, ih (n / 2) (m / 2) l (by omega)]
              have hiff : (m + 1 = n + 1) ↔ (m / 2 = n / 2) := by omega
              by_cases hd : m / 2 = n / 2
              · rw [if_pos hd, if_pos (hiff.mpr hd)]
              · rw [if_neg hd, if_neg (mt hiff.mp hd), if_pos hm]
            · rw [if_neg hm, if_neg (by omega), if_neg hm]
          · rw [if_neg hn]; unfold ITree.getOpt
            by_cases hm : m % 2 = 0
            · rw [if_pos hm, if_neg (by omega), if_pos hm]
            · rw [if_neg hm, ih (n / 2) (m / 2) r (by omega)]
              have hiff : (m + 1 = n + 1) ↔ (m / 2 = n / 2) := by omega
              by_cases hd : m / 2 = n / 2
              · rw [if_pos hd, if_pos (hiff.mpr hd)]
              · rw [if_neg hd, if_neg (mt hiff.mp hd), if_neg hm]

theorem ITree.getOpt_set {α : Type} (x : α) (i j : ℕ) (t : ITree α) :
    (t.set i x).getOpt j = if j = i then some x else t.getOpt j :=
  ITree.getOpt_setD x i i j t (Nat.le_refl i)

theorem ITree.get_set {α : Type} (t : ITree α) (i j : ℕ) (x d : α) :
    (t.set i x).get j d = if j = i then x else t.get j d := by
  unfold ITree.get
  rw [ITree.getOpt_set]
  by_cases h : j = i <;> simp [h]

/-! ### 4.2 Algebraic `SC3.keys` Proof (Zero `tpair` Kernel Unfolding) -/

theorem mem_nrm1_fst {r : CS1} {e : ℕ × ℚ} (he : e ∈ nrm1 r) : e.1 ∈ r.map Prod.fst := by
  have h1 : e ∈ normG ltN 12 r := List.mem_of_mem_filter he
  have h2 : ∀ (d : ℕ) (s : CS1) (x : ℕ × ℚ), x ∈ normG ltN d s → x.1 ∈ s.map Prod.fst :=
    fun d s x hx => (mem_normG_fst ltN d s x.1).mp (List.mem_map_of_mem hx)
  exact h2 12 r e h1

theorem mem_mul1_fst {a b : CS1} {k : ℕ} (hk : k ∈ (mul1 a b).map Prod.fst) :
    ∃ ea ∈ a, ∃ eb ∈ b, k = ea.1 + eb.1 ∨ k = Thomson.Sem.dist ea.1 eb.1 := by
  simp only [mul1, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain ⟨⟨k', q'⟩, ⟨ea, hea, eb, heb, hpr⟩, hkeq⟩ := hk
  dsimp only at hkeq; subst hkeq
  rcases hpr with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨ea, hea, eb, heb, Or.inl rfl⟩
  · exact ⟨ea, hea, eb, heb, Or.inr rfl⟩

theorem dist_le_add (a b : ℕ) : Thomson.Sem.dist a b ≤ a + b := by
  unfold Thomson.Sem.dist; split_ifs <;> omega

theorem tbase_deg (sc : Scheme) (g : ℕ) {e : ℕ × ℚ} (he : e ∈ sc.tbase g) : e.1 ≤ 2 := by
  unfold Scheme.tbase at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> omega

theorem tpair_deg (sc : Scheme) (g : ℕ) :
    ∀ t : ℕ, (∀ e ∈ (sc.tpair g t).1, e.1 ≤ 2 * t) ∧ (∀ e ∈ (sc.tpair g t).2, e.1 ≤ 2 * (t + 1))
  | 0 => by
      simp only [Scheme.tpair, List.mem_singleton]
      refine ⟨?_, fun e he => tbase_deg sc g he⟩
      intro e he; subst he; omega
  | t + 1 => by
      obtain ⟨ih1, ih2⟩ := tpair_deg sc g t
      refine ⟨ih2, ?_⟩
      intro e he
      simp only [Scheme.tpair] at he
      have hm := mem_nrm1_fst he
      rw [List.map_append, List.mem_append] at hm
      rcases hm with hm1 | hm2
      · obtain ⟨ea, hea, eb, heb, hcomb⟩ := mem_mul1_fst hm1
        simp only [sc1, List.mem_map] at hea
        obtain ⟨ea0, hea0, rfl⟩ := hea
        have ha := tbase_deg sc g hea0
        have hb := ih2 eb heb
        have hd := dist_le_add ea0.1 eb.1
        dsimp only at hcomb
        rcases hcomb with h1 | h2 <;> omega
      · simp only [sc1, List.mem_map] at hm2
        obtain ⟨x, ⟨e0, he0, rfl⟩, hx⟩ := hm2
        have h0 := ih1 e0 he0
        dsimp only at hx
        omega

theorem sc3_keys_of_le (sc : Scheme) (hA : 2 * sc.maxd + 1 ≤ sc.A) :
    ∀ g < 5, ∀ t ≤ sc.maxd, (nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)]
      (sc.tpair g t).1)).all (fun e => decide (e.1 ≤ sc.A)) = true := by
  intro g _ t ht
  rw [List.all_eq_true]
  intro e he
  rw [decide_eq_true_eq]
  have hm := mem_nrm1_fst he
  obtain ⟨ea, hea, eb, heb, hcomb⟩ := mem_mul1_fst hm
  have hb := (tpair_deg sc g t).1 eb heb
  have ha : ea.1 ≤ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hea
    rcases hea with rfl | rfl <;> omega
  have hd := dist_le_add ea.1 eb.1
  rcases hcomb with h1 | h2 <;> omega

/-! ### 4.3 Fast Single-Unpack Deduplicated `allKeysFast` -/

def pr1Keys (a b : ℕ) : List ℕ :=
  if a = 0 then [b]
  else if b = 0 then [a]
  else if a = b then [a + b, 0]
  else [a + b, Thomson.Sem.dist a b]

theorem mem_pr1Keys (a b x : ℕ) (hx : x = a + b ∨ x = Thomson.Sem.dist a b) : x ∈ pr1Keys a b := by
  unfold pr1Keys Thomson.Sem.dist at *
  split_ifs at * <;> simp_all

def pr3KeysFast (k l : K3) : List K3 :=
  (pr1Keys k.1 l.1).flatMap fun x =>
    (pr1Keys k.2.1 l.2.1).flatMap fun y =>
      (pr1Keys k.2.2 l.2.2).map fun z => (x, y, z)

theorem mem_pr3Keys_fast {k l x : K3} (hx : x ∈ pr3Keys k l) : x ∈ pr3KeysFast k l := by
  obtain ⟨x1, x2, x3⟩ := x
  have h123 : (x1 = k.1 + l.1 ∨ x1 = Thomson.Sem.dist k.1 l.1) ∧
      (x2 = k.2.1 + l.2.1 ∨ x2 = Thomson.Sem.dist k.2.1 l.2.1) ∧
      (x3 = k.2.2 + l.2.2 ∨ x3 = Thomson.Sem.dist k.2.2 l.2.2) := by
    simp only [pr3Keys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  unfold pr3KeysFast
  rw [List.mem_flatMap]
  refine ⟨x1, mem_pr1Keys _ _ _ h123.1, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨x2, mem_pr1Keys _ _ _ h123.2.1, ?_⟩
  exact List.mem_map.mpr ⟨x3, mem_pr1Keys _ _ _ h123.2.2, rfl⟩

def strictK3List {α : Type*} : CS3 → List K3 → (List K3 → α) → α
  | [], acc, k => k acc.reverse
  | (p, _) :: rest, acc, k =>
      withStrictK3 p fun p' => strictK3List rest (p' :: acc) k

theorem strictK3List_eq {α : Type*} : ∀ (p : CS3) (acc : List K3) (k : List K3 → α),
    strictK3List p acc k = k (acc.reverse ++ p.map Prod.fst)
  | [], acc, k => by simp [strictK3List]
  | (x, _) :: rest, acc, k => by
      simp [strictK3List, withStrictK3_eq, strictK3List_eq rest (x :: acc) k]

def withWKTree : List CS3 → ℕ → ITree (List K3) → (ITree (List K3) → Bool) → Bool
  | [], _, wt, k => k wt
  | p :: ps, idx, wt, k =>
      strictK3List p [] fun ks =>
        wt.setStrict idx ks fun wt' => withWKTree ps (idx + 1) wt' k

def keysFastTree (supp : ℕ → K3 → Bool) (wt : ITree (List K3)) (ps : List Part) : Bool :=
  ps.all fun p =>
    let ks12 := pr3KeysFast p.k1 p.k2
    let ws := wt.get p.w []
    ks12.all fun k12 => ws.all fun kw => (pr3KeysFast k12 kw).all (supp p.g)

def blkKeysFastTree (supp : ℕ → K3 → Bool) (wt : ITree (List K3)) (n : ℕ) (sp : BSpec) : Bool :=
  (List.range n).all fun j => (List.range (j + 1)).all fun i => keysFastTree supp wt (sp.parts i j)

def allKeysFast (supp : ℕ → K3 → Bool) (W : List CS3)
    (specs : List (ℕ × BSpec)) (nnSpecs : List (List Part)) : Bool :=
  withWKTree W 0 .leaf fun wt =>
    specs.all (fun ns => blkKeysFastTree supp wt ns.1 ns.2) &&
    nnSpecs.all (keysFastTree supp wt)

theorem withWKTree_get : ∀ (ps : List CS3) (idx : ℕ) (wt : ITree (List K3)) (k : ITree (List K3) → Bool),
    withWKTree ps idx wt k = true →
    ∃ wtFinal : ITree (List K3), k wtFinal = true ∧
      ∀ j : ℕ, wtFinal.get j [] =
        if j < idx then wt.get j []
        else if j < idx + ps.length then (ps.getD (j - idx) []).map Prod.fst
        else wt.get j []
  | [], idx, wt, k, h => by
      refine ⟨wt, h, fun j => ?_⟩
      simp only [List.length_nil, Nat.add_zero]
      split_ifs <;> rfl
  | p :: ps, idx, wt, k, h => by
      simp only [withWKTree, strictK3List_eq, List.reverse_nil, List.nil_append, ITree.setStrict_eq] at h
      obtain ⟨wtFinal, hk, hget⟩ := withWKTree_get ps (idx + 1) (wt.set idx (p.map Prod.fst)) k h
      refine ⟨wtFinal, hk, fun j => ?_⟩
      rw [hget j]
      by_cases hj1 : j < idx
      · have hne : j ≠ idx := by omega
        have hj2 : j < idx + 1 := by omega
        simp [hj1, hj2, ITree.get_set, hne]
      · by_cases hj_eq : j = idx
        · subst hj_eq
          have hlt1 : j < j + 1 := by omega
          simp [hlt1, ITree.get_set]
        · have hgt : ¬ (j < idx + 1) := by omega
          simp only [List.length_cons, hj1, hgt, ↓reduceIte, ITree.get_set, if_neg hj_eq]
          by_cases hj3 : j < idx + 1 + ps.length
          · have hj3' : j < idx + (ps.length + 1) := by omega
            rw [if_pos hj3, if_pos hj3']
            have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
            rw [hsub, List.getD_cons_succ]
          · have hj3' : ¬ (j < idx + (ps.length + 1)) := by omega
            rw [if_neg hj3, if_neg hj3']

theorem keysFastTree_to_keysOK (supp : ℕ → K3 → Bool) (W : List CS3) (wt : ITree (List K3))
    (hwt : ∀ w : ℕ, wt.get w [] = (W.getD w []).map Prod.fst) (ps : List Part)
    (hf : keysFastTree supp wt ps = true) : keysOK supp W ps = true := by
  simp only [keysFastTree, keysOK, List.all_eq_true] at hf ⊢
  intro p hp k12 hk12 ew hew k hk
  have h12' := mem_pr3Keys_fast hk12
  have hew' : ew.1 ∈ wt.get p.w [] := by rw [hwt]; exact List.mem_map_of_mem hew
  have hk' := mem_pr3Keys_fast hk
  exact hf p hp k12 h12' ew.1 hew' k hk'

theorem allKeysFast_sound {supp : ℕ → K3 → Bool} {W : List CS3}
    {specs : List (ℕ × BSpec)} {nnSpecs : List (List Part)}
    (h : allKeysFast supp W specs nnSpecs = true) :
    allBlkKeysOK supp W specs = true ∧ allNNKeysOK supp W nnSpecs = true := by
  unfold allKeysFast at h
  obtain ⟨wt, hk, hget⟩ := withWKTree_get W 0 .leaf _ h
  have hwt : ∀ w : ℕ, wt.get w [] = (W.getD w []).map Prod.fst := by
    intro w
    rw [hget w]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
    by_cases hw : w < W.length
    · rw [if_pos hw]
    · rw [if_neg hw]
      have hnil : W.getD w [] = [] := List.getD_eq_default W [] (by omega)
      rw [hnil]; rfl
  simp only [Bool.and_eq_true, List.all_eq_true] at hk
  refine ⟨?_, ?_⟩
  · unfold allBlkKeysOK blkKeysOK
    simp only [List.all_eq_true]
    intro ns hns j hj i hi
    have hb := hk.1 ns hns
    simp only [blkKeysFastTree, List.all_eq_true] at hb
    exact keysFastTree_to_keysOK supp W wt hwt _ (hb j hj i hi)
  · unfold allNNKeysOK
    simp only [List.all_eq_true]
    intro ps hps
    exact keysFastTree_to_keysOK supp W wt hwt ps (hk.2 ps hps)

/-! ### 4.4 1-Step Polynomial Recurrence Checker `checkWSpecs` -/

inductive WSpec where
  | plain (rhs : CS3)
  | powStep (x : CS3) (prev : ℕ)
  | q2 (X : UVT) (idx1 : ℕ)
  | qStep (X : UVT) (idx1 idx2 : ℕ)
  | leg2 (x : CS3) (idx1 : ℕ)
  | legStep (x : CS3) (n idx1 idx2 : ℕ)

def WSpec.depsLt (idx : ℕ) : WSpec → Bool
  | .plain _ => true
  | .powStep _ prev => decide (prev < idx)
  | .q2 _ idx1 => decide (idx1 < idx)
  | .qStep _ idx1 idx2 => decide (idx1 < idx) && decide (idx2 < idx)
  | .leg2 _ idx1 => decide (idx1 < idx)
  | .legStep _ _ idx1 idx2 => decide (idx1 < idx) && decide (idx2 < idx)

def evalWSpecAt (getW : ℕ → CS3) : WSpec → CS3
  | .plain rhs => rhs
  | .powStep x prev => mulN (getW prev) x
  | .q2 X idx1 => linN [(2, mulN X.cc (getW idx1)), (-1, mulN X.zz one3)]
  | .qStep X idx1 idx2 => linN [(2, mulN X.cc (getW idx2)), (-1, mulN X.zz (getW idx1))]
  | .leg2 x idx1 => linN [((3 : ℚ) / 2, mulN x (getW idx1)), (-((1 : ℚ) / 2), one3)]
  | .legStep x n idx1 idx2 =>
      linN [((2 * n + 3 : ℚ) / (n + 2), mulN x (getW idx2)), (-((n + 1 : ℚ) / (n + 2)), getW idx1)]

theorem evalWSpecAt_congr {idx : ℕ} {f g : ℕ → CS3} (hfg : ∀ i < idx, f i = g i)
    (sp : WSpec) (hd : sp.depsLt idx = true) : evalWSpecAt f sp = evalWSpecAt g sp := by
  cases sp <;> simp only [WSpec.depsLt, Bool.and_eq_true, decide_eq_true_eq, evalWSpecAt] at hd ⊢
  · rw [hfg _ hd]
  · rw [hfg _ hd]
  · rw [hfg _ hd.1, hfg _ hd.2]
  · rw [hfg _ hd]
  · rw [hfg _ hd.1, hfg _ hd.2]

def checkWSpecsAux : List CS3 → List WSpec → ℕ → ITree CS3 → Bool
  | [], [], _, _ => true
  | w :: ws, sp :: sps, idx, wt =>
      if sp.depsLt idx && decide (w = evalWSpecAt (fun i => wt.get i []) sp) then
        wt.setStrict idx w fun wt' => checkWSpecsAux ws sps (idx + 1) wt'
      else false
  | _, _, _, _ => false

def checkWSpecs (W : List CS3) (specs : List WSpec) : Bool :=
  checkWSpecsAux W specs 0 .leaf

theorem checkWSpecsAux_sound (W0 : List CS3) :
    ∀ (ws : List CS3) (sps : List WSpec) (idx : ℕ) (wt : ITree CS3),
    (∀ i < idx, wt.get i [] = W0.getD i []) →
    (∀ d < ws.length, W0.getD (idx + d) [] = ws.getD d []) →
    checkWSpecsAux ws sps idx wt = true →
    ∀ d < sps.length, W0.getD (idx + d) [] = evalWSpecAt (fun i => W0.getD i []) (sps.getD d (.plain []))
  | [], [], _, _, _, _, _, d, hd => by simp at hd
  | [], _ :: _, _, _, _, _, h, _, _ => by simp [checkWSpecsAux] at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp [checkWSpecsAux] at h
  | w :: ws, sp :: sps, idx, wt, hinv, hW, h, d, hd => by
      simp only [checkWSpecsAux, ITree.setStrict_eq] at h
      split_ifs at h with hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hw0 : W0.getD idx [] = w := by simpa using hW 0 (by simp)
      have hinv' : ∀ i < idx + 1, (wt.set idx w).get i [] = W0.getD i [] := by
        intro i hi
        rw [ITree.get_set]
        by_cases hieq : i = idx
        · subst hieq; rw [if_pos rfl, hw0]
        · rw [if_neg hieq]; exact hinv i (by omega)
      have hW' : ∀ d' < ws.length, W0.getD (idx + 1 + d') [] = ws.getD d' [] := by
        intro d' hd'
        have := hW (d' + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d'] using this
      cases d with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [hw0, hok.2]
          exact evalWSpecAt_congr hinv sp hok.1
      | succ d' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hd
          have hrec := checkWSpecsAux_sound W0 ws sps (idx + 1) (wt.set idx w) hinv' hW' h d' hd
          simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hrec

theorem checkWSpecs_eval {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k : ℕ) (sp : WSpec)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = sp) :
    W.getD k [] = evalWSpecAt (fun i => W.getD i []) sp := by
  have h0 := checkWSpecsAux_sound W W specs 0 .leaf (fun _ hi => by omega) (fun d _ => by simp) h k hk
  rw [Nat.zero_add, hsp] at h0
  exact h0

theorem checkWSpecs_plain {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k : ℕ) (rhs : CS3)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .plain rhs) :
    W.getD k [] = rhs :=
  checkWSpecs_eval h k (.plain rhs) hk hsp

theorem checkWSpecs_powStep {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k prev deg : ℕ) (x : CS3)
    (hprev : W.getD prev [] = powN x deg)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .powStep x prev) :
    W.getD k [] = powN x (deg + 1) := by
  rw [checkWSpecs_eval h k (.powStep x prev) hk hsp]
  dsimp only [evalWSpecAt]
  unfold powN
  rw [hprev]

theorem checkWSpecs_q2 {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k idx1 : ℕ) (X : UVT)
    (h1 : W.getD idx1 [] = X.q 1)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .q2 X idx1) :
    W.getD k [] = X.q 2 := by
  rw [checkWSpecs_eval h k (.q2 X idx1) hk hsp]
  dsimp only [evalWSpecAt]
  rw [h1]
  unfold UVT.q UVT.qpair
  rfl

theorem checkWSpecs_qStep {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k l idx1 idx2 : ℕ) (X : UVT)
    (h1 : W.getD idx1 [] = X.q l) (h2 : W.getD idx2 [] = X.q (l + 1))
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .qStep X idx1 idx2) :
    W.getD k [] = X.q (l + 2) := by
  rw [checkWSpecs_eval h k (.qStep X idx1 idx2) hk hsp]
  dsimp only [evalWSpecAt]
  rw [h1, h2]
  show _ = (X.qpair (l + 1)).2
  unfold UVT.qpair UVT.q
  rfl

theorem checkWSpecs_leg2 {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k idx1 : ℕ) (x : CS3)
    (h1 : W.getD idx1 [] = (Thomson.Cap55.legS x 1).1)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .leg2 x idx1) :
    W.getD k [] = (Thomson.Cap55.legS x 2).1 := by
  rw [checkWSpecs_eval h k (.leg2 x idx1) hk hsp]
  dsimp only [evalWSpecAt]
  rw [h1]
  have hx1 : (Thomson.Cap55.legS x 1).1 = x := rfl
  rw [hx1]
  show linN [((3 : ℚ) / 2, mulN x x), (-((1 : ℚ) / 2), one3)] =
    linN [((2 * (0 : ℕ) + 3 : ℚ) / ((0 : ℕ) + 2), mulN x x), (-(((0 : ℕ) + 1 : ℚ) / ((0 : ℕ) + 2)), one3)]
  congr 1
  norm_num

theorem checkWSpecs_legStep {W : List CS3} {specs : List WSpec}
    (h : checkWSpecs W specs = true) (k n idx1 idx2 : ℕ) (x : CS3)
    (h1 : W.getD idx1 [] = (Thomson.Cap55.legS x n).1)
    (h2 : W.getD idx2 [] = (Thomson.Cap55.legS x (n + 1)).1)
    (hk : k < specs.length) (hsp : specs.getD k (.plain []) = .legStep x n idx1 idx2) :
    W.getD k [] = (Thomson.Cap55.legS x (n + 2)).1 := by
  rw [checkWSpecs_eval h k (.legStep x n idx1 idx2) hk hsp]
  dsimp only [evalWSpecAt]
  rw [h1, h2]
  have hstep : (Thomson.Cap55.legS x (n + 1)).1 = (Thomson.Cap55.legS x n).2 := rfl
  rw [hstep]
  rfl

/-! ### 4.5 Pure-`ℤ` Direct Spec Evaluator `checkSpecInt` & Soundness `check_of_checkSpecInt` -/

/-! #### 4.5.1 Polymorphic `lsumQ` & `lsumZ` Linearity -/

def lsumQ {κ : Type*} (f : κ → ℚ) (l : List (κ × ℚ)) : ℚ :=
  (l.map fun e => e.2 * f e.1).sum

theorem lsumQ_nil {κ : Type*} (f : κ → ℚ) : lsumQ f [] = 0 := rfl
theorem lsumQ_cons {κ : Type*} (f : κ → ℚ) (e : κ × ℚ) (l : List (κ × ℚ)) :
    lsumQ f (e :: l) = e.2 * f e.1 + lsumQ f l := by simp [lsumQ]
theorem lsumQ_append {κ : Type*} (f : κ → ℚ) (a b : List (κ × ℚ)) :
    lsumQ f (a ++ b) = lsumQ f a + lsumQ f b := by simp [lsumQ]

theorem lsumQ_insG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (f : κ → ℚ) (c : κ) (v : ℚ) :
    ∀ l : List (κ × ℚ), lsumQ f (insG lt c v l) = v * f c + lsumQ f l
  | [] => by simp [insG, lsumQ]
  | (c', v') :: rest => by
      by_cases h1 : c = c'
      · subst h1
        have e : insG lt c v ((c, v') :: rest) = (c, v + v') :: rest := by simp [insG]
        rw [e, lsumQ_cons, lsumQ_cons]; ring
      · by_cases h2 : lt c c' = true
        · have e : insG lt c v ((c', v') :: rest) = (c, v) :: (c', v') :: rest := by simp [insG, h1, h2]
          rw [e, lsumQ_cons]
        · have e : insG lt c v ((c', v') :: rest) = (c', v') :: insG lt c v rest := by simp [insG, h1, h2]
          rw [e, lsumQ_cons, lsumQ_cons, lsumQ_insG lt f c v rest]; ring

theorem lsumQ_mergeG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (f : κ → ℚ) :
    ∀ a b : List (κ × ℚ), lsumQ f (mergeG lt a b) = lsumQ f a + lsumQ f b
  | [], b => by simp [mergeG, lsumQ]
  | e :: a, b => by
      show lsumQ f (insG lt e.1 e.2 (mergeG lt a b)) = _
      rw [lsumQ_insG, lsumQ_mergeG lt f a b, lsumQ_cons]; ring

theorem lsumQ_normG {κ : Type*} [DecidableEq κ] (lt : κ → κ → Bool) (f : κ → ℚ) :
    ∀ (d : ℕ) (r : List (κ × ℚ)), lsumQ f (normG lt d r) = lsumQ f r
  | 0, r => by show lsumQ f (mergeG lt r []) = lsumQ f r; rw [lsumQ_mergeG, lsumQ_nil, add_zero]
  | d + 1, r => by
      simp only [normG]
      split_ifs
      · rw [lsumQ_mergeG, lsumQ_nil, add_zero]
      · rw [lsumQ_mergeG, lsumQ_normG lt f d, lsumQ_normG lt f d, ← lsumQ_append, List.take_append_drop]

theorem lsumQ_nzG {κ : Type*} (f : κ → ℚ) : ∀ c : List (κ × ℚ), lsumQ f (nzG c) = lsumQ f c
  | [] => rfl
  | e :: c => by
      have ih := lsumQ_nzG f c
      unfold nzG at ih ⊢
      by_cases h : e.2 = 0
      · rw [List.filter_cons_of_neg (by simp [h]), lsumQ_cons, h, zero_mul, zero_add, ih]
      · rw [List.filter_cons_of_pos (by simp [h]), lsumQ_cons, lsumQ_cons, ih]

theorem lsumQ_nrmR (f : ℕ → ℚ) (r : Row) : lsumQ f (nrmR r) = lsumQ f r := by
  unfold nrmR; rw [lsumQ_nzG, lsumQ_normG]

theorem lsumQ_nrm1 (f : ℕ → ℚ) (c : CS1) : lsumQ f (nrm1 c) = lsumQ f c := by
  unfold nrm1; rw [lsumQ_nzG, lsumQ_normG]

theorem lsumQ_nrm3 (f : K3 → ℚ) (c : CS3) : lsumQ f (nrm3 c) = lsumQ f c := by
  unfold nrm3; rw [lsumQ_nzG, lsumQ_normG]

theorem coeffQ_eq_lsumQ : ∀ (r : Row) (g : ℕ), coeffQ r g = lsumQ (fun c => if c = g then 1 else 0) r
  | [], _ => rfl
  | (c, v) :: rest, g => by
      simp only [coeffQ, lsumQ_cons, coeffQ_eq_lsumQ rest g]
      by_cases h : c = g <;> simp [h]

theorem coeffQ_nrmR (r : Row) (g : ℕ) : coeffQ (nrmR r) g = coeffQ r g := by
  rw [coeffQ_eq_lsumQ, coeffQ_eq_lsumQ, lsumQ_nrmR]

theorem lsumQ_rsc (w : ℚ) (f : ℕ → ℚ) : ∀ r : Row, lsumQ f (rsc w r) = w * lsumQ f r
  | [] => by simp [rsc, lsumQ]
  | (c, v) :: rest => by
      have ih := lsumQ_rsc w f rest
      unfold rsc at ih ⊢
      simp only [List.map_cons, lsumQ_cons, ih]; ring

theorem lsumQ_rlin (f : ℕ → ℚ) : ∀ ts : List (ℚ × Row),
    lsumQ f (rlin ts) = (ts.map fun t => t.1 * lsumQ f t.2).sum
  | [] => rfl
  | t :: ts => by
      have ih := lsumQ_rlin f ts
      unfold rlin at ih ⊢
      simp only [List.flatMap_cons, lsumQ_append, lsumQ_rsc, List.map_cons, List.sum_cons, ih]

theorem coeffQ_rlin (ts : List (ℚ × Row)) (g : ℕ) :
    coeffQ (rlin ts) g = (ts.map fun t => t.1 * coeffQ t.2 g).sum := by
  rw [coeffQ_eq_lsumQ, lsumQ_rlin]
  apply congrArg List.sum; apply List.map_congr_left
  intro t _; rw [coeffQ_eq_lsumQ]

theorem lsumQ_opR (f : ℕ → ℚ) (mom : K3 → Row) (c : CS3) :
    lsumQ f (opR mom c) = lsumQ (fun k => lsumQ f (mom k)) c := by
  unfold opR
  rw [lsumQ_rlin, List.map_map]; rfl

theorem lsumQ_sc1 (w : ℚ) (f : ℕ → ℚ) : ∀ c : CS1, lsumQ f (sc1 w c) = w * lsumQ f c
  | [] => by simp [sc1, lsumQ]
  | (c, v) :: rest => by
      have ih := lsumQ_sc1 w f rest
      unfold sc1 at ih ⊢
      simp only [List.map_cons, lsumQ_cons, ih]; ring

def lsumZ (f : ℕ → ℚ) (rz : RowZ) : ℚ :=
  (rz.map fun e => (e.2 : ℚ) * f e.1).sum

theorem coeffZ_eq_lsumZ : ∀ (rz : RowZ) (g : ℕ),
    (coeffZ rz g : ℚ) = lsumZ (fun c => if c = g then 1 else 0) rz
  | [], _ => rfl
  | (c, v) :: rest, g => by
      have ih := coeffZ_eq_lsumZ rest g
      unfold lsumZ at ih ⊢
      simp only [coeffZ, Int.cast_add, List.map_cons, List.sum_cons, ← ih]
      by_cases h : c = g <;> simp [h]

theorem lsumZ_reverseAux (f : ℕ → ℚ) : ∀ a b : RowZ,
    lsumZ f (List.reverseAux a b) = lsumZ f a + lsumZ f b
  | [], b => by simp [List.reverseAux, lsumZ]
  | e :: a, b => by
      rw [List.reverseAux, lsumZ_reverseAux f a (e :: b)]
      simp only [lsumZ, List.map_cons, List.sum_cons]; ring

theorem lsumZ_reverse (f : ℕ → ℚ) (a : RowZ) : lsumZ f a.reverse = lsumZ f a := by
  change lsumZ f (List.reverseAux a []) = lsumZ f a
  rw [lsumZ_reverseAux]; simp [lsumZ]

theorem lsumZ_mergeRowZAux (f : ℕ → ℚ) : ∀ a b acc : RowZ,
    lsumZ f (mergeRowZAux a b acc) = lsumZ f acc + lsumZ f a + lsumZ f b := by
  intro a
  induction a with
  | nil =>
    intro b acc
    simp only [mergeRowZAux]; rw [lsumZ_reverseAux]; simp only [lsumZ, List.map_nil, List.sum_nil]; ring
  | cons ea as iha =>
    obtain ⟨ca, va⟩ := ea
    intro b
    induction b with
    | nil =>
      intro acc
      simp only [mergeRowZAux, mergeRowZStep]; rw [lsumZ_reverseAux]; simp only [lsumZ, List.map_nil, List.sum_nil]; ring
    | cons eb bs ihb =>
      obtain ⟨cb, vb⟩ := eb
      intro acc
      simp only [mergeRowZAux, mergeRowZStep]
      by_cases hlt : Nat.blt ca cb = true
      · rw [if_pos hlt, iha ((cb, vb) :: bs) ((ca, va) :: acc)]
        simp only [lsumZ, List.map_cons, List.sum_cons]; ring
      · rw [if_neg hlt]
        by_cases heq : Nat.beq ca cb = true
        · rw [if_pos heq, withStrictInt_eq]
          have hcab : ca = cb := Nat.eq_of_beq_eq_true heq; subst hcab
          split_ifs with hs0
          · have hs : va + vb = 0 := beq_iff_eq.mp hs0
            have hsQ : (va : ℚ) + (vb : ℚ) = 0 := by exact_mod_cast hs
            rw [iha bs acc]
            simp only [lsumZ, List.map_cons, List.sum_cons]
            linear_combination -hsQ * f ca
          · rw [iha bs ((ca, va + vb) :: acc)]
            simp only [lsumZ, List.map_cons, List.sum_cons, Int.cast_add]; ring
        · rw [if_neg heq]
          change lsumZ f (mergeRowZAux ((ca, va) :: as) bs ((cb, vb) :: acc)) = _
          rw [ihb ((cb, vb) :: acc)]
          simp only [lsumZ, List.map_cons, List.sum_cons]; ring

theorem lsumZ_mergeRowZ (f : ℕ → ℚ) (a b : RowZ) :
    lsumZ f (mergeRowZ a b) = lsumZ f a + lsumZ f b := by
  unfold mergeRowZ; rw [lsumZ_mergeRowZAux]; simp [lsumZ]

theorem lsumZ_mergePairsZ (f : ℕ → ℚ) : ∀ rs acc : List RowZ,
    ((mergePairsZ rs acc).map (lsumZ f)).sum = (acc.map (lsumZ f)).sum + (rs.map (lsumZ f)).sum
  | [], acc => by simp [mergePairsZ]
  | [r], acc => by simp [mergePairsZ]
  | r1 :: r2 :: rest, acc => by
      simp only [mergePairsZ, lsumZ_mergePairsZ f rest (mergeRowZ r1 r2 :: acc),
        List.map_cons, List.sum_cons, lsumZ_mergeRowZ]; ring

theorem lsumZ_foldl_merge (f : ℕ → ℚ) : ∀ (rs : List RowZ) (r : RowZ),
    lsumZ f (rs.foldl mergeRowZ r) = lsumZ f r + (rs.map (lsumZ f)).sum
  | [], r => by simp
  | x :: rs, r => by
      simp only [List.foldl_cons, lsumZ_foldl_merge f rs (mergeRowZ r x),
        lsumZ_mergeRowZ, List.map_cons, List.sum_cons]; ring

theorem lsumZ_mergeAllZ (f : ℕ → ℚ) : ∀ (fuel : ℕ) (rs : List RowZ),
    lsumZ f (mergeAllZ fuel rs) = (rs.map (lsumZ f)).sum
  | _, [] => by simp [mergeAllZ, lsumZ]
  | _, [r] => by simp [mergeAllZ]
  | 0, r1 :: r2 :: rest => by
      show lsumZ f ((r2 :: rest).foldl mergeRowZ r1) = _
      rw [lsumZ_foldl_merge]; simp
  | fuel + 1, r1 :: r2 :: rest => by
      show lsumZ f (mergeAllZ fuel (mergePairsZ (r1 :: r2 :: rest) [])) = _
      rw [lsumZ_mergeAllZ f fuel, lsumZ_mergePairsZ]; simp

theorem lsumZ_scaleRowZ (f : ℕ → ℚ) (mul : ℤ) (r : RowZ) :
    lsumZ f (scaleRowZ mul r) = (mul : ℚ) * lsumZ f r := by
  unfold scaleRowZ
  by_cases h1 : (mul == 1) = true
  · rw [if_pos h1]; have := beq_iff_eq.mp h1; subst this; simp
  · rw [if_neg h1]
    by_cases h0 : (mul == 0) = true
    · rw [if_pos h0]; have := beq_iff_eq.mp h0; subst this; simp [lsumZ]
    · rw [if_neg h0, scaleRowZAux_eq, List.reverse_nil, List.nil_append]
      induction r with
      | nil => simp [lsumZ]
      | cons e rest ih =>
          simp only [List.map_cons, lsumZ, List.sum_cons, Int.cast_mul] at ih ⊢
          rw [ih]; ring

theorem scaleMulRowAux_lsumZ (S z : ℤ) (zQ : ℚ) (S_z : ℤ) (hz : (z : ℚ) = zQ * (S_z : ℚ))
    (f : ℕ → ℚ) : ∀ (r : Row) (acc rz : RowZ), scaleMulRowAux S z r acc = some rz →
    lsumZ f rz = lsumZ f acc + zQ * lsumQ f r * ((S_z * S : ℤ) : ℚ)
  | [], acc, rz, h => by
      simp only [scaleMulRowAux, Option.some.injEq] at h; subst h
      simp [lsumZ_reverse, lsumQ]
  | (c, v) :: rest, acc, rz, h => by
      simp only [scaleMulRowAux] at h
      cases hs : scaleQ S v with
      | none => simp [hs] at h
      | some m =>
          rw [hs] at h
          dsimp only at h
          rw [withStrictInt_eq] at h
          have hm : (m : ℚ) = v * (S : ℚ) := scaleQ_sound hs
          split_ifs at h with hmz
          · have hmz0 : z * m = 0 := beq_iff_eq.mp hmz
            have hmzQ : zQ * v * ((S_z * S : ℤ) : ℚ) = 0 := by
              calc zQ * v * ((S_z * S : ℤ) : ℚ)
                  = (zQ * (S_z : ℚ)) * (v * (S : ℚ)) := by push_cast; ring
                _ = (((z * m : ℤ)) : ℚ) := by rw [← hz, ← hm]; push_cast; ring
                _ = 0 := by simp [hmz0]
            rw [scaleMulRowAux_lsumZ S z zQ S_z hz f rest acc rz h, lsumQ_cons]
            linear_combination -(hmzQ * f c)
          · rw [scaleMulRowAux_lsumZ S z zQ S_z hz f rest ((c, z * m) :: acc) rz h]
            simp only [lsumZ, lsumQ_cons, List.map_cons, List.sum_cons, Int.cast_mul, hz, hm]
            ring

theorem scaleRow1_lsumZ {S : ℤ} {r : Row} {rz : RowZ}
    (h : scaleMulRow S 1 r = some rz) (f : ℕ → ℚ) :
    lsumZ f rz = lsumQ f r * (S : ℚ) := by
  unfold scaleMulRow at h
  have h10 : ((1 : ℤ) == 0) = false := rfl
  rw [h10] at h
  have := scaleMulRowAux_lsumZ S 1 1 1 (by simp) f r [] rz h
  simpa [lsumZ] using this

/-! #### 4.5.2 Pure-`ℤ` `mul1Z` & `buildUniTree` (`tpair` & `unimomRow`) -/

def mul1TermZ (ea eb : ℕ × ℤ) : RowZ :=
  withStrictInt (ea.2 * eb.2) fun p =>
    if p == 0 then []
    else mergeRowZ [(ea.1 + eb.1, p)] [(Thomson.Sem.dist ea.1 eb.1, p)]

def mul1Z (a b : RowZ) : RowZ :=
  mergeAllZ 12 (a.flatMap fun ea => b.map fun eb => mul1TermZ ea eb)

theorem sum_flatMap_Q {α : Type*} (l : List α) (g : α → List ℚ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_map_mul_lQ {α : Type*} (l : List α) (g : α → ℚ) (c : ℚ) :
    (l.map fun a => c * g a).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_mul_rQ {α : Type*} (l : List α) (g : α → ℚ) (c : ℚ) :
    (l.map fun a => g a * c).sum = (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsumZ_mul1Z (f : ℕ → ℚ) (a b : RowZ) :
    lsumZ f (mul1Z a b) = lsumZ (fun ka => lsumZ (fun kb => f (ka + kb) + f (Thomson.Sem.dist ka kb)) b) a := by
  unfold mul1Z
  rw [lsumZ_mergeAllZ, List.map_flatMap, sum_flatMap_Q]
  conv_rhs => unfold lsumZ
  apply congrArg List.sum; apply List.map_congr_left
  intro ea _
  rw [List.map_map]
  conv_rhs => unfold lsumZ; rw [← sum_map_mul_lQ]
  apply congrArg List.sum; apply List.map_congr_left
  intro eb _
  simp only [Function.comp_apply, mul1TermZ, withStrictInt_eq]
  split_ifs with hp
  · have hp0 : ea.2 * eb.2 = 0 := beq_iff_eq.mp hp
    have hpQ : (ea.2 : ℚ) * (eb.2 : ℚ) = 0 := by exact_mod_cast hp0
    simp [lsumZ, ← mul_assoc, hpQ]
  · rw [lsumZ_mergeRowZ]
    simp only [lsumZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_mul]
    ring

theorem lsumQ_mul1_sc2 (f : ℕ → ℚ) (a b : CS1) :
    lsumQ f (mul1 (sc1 2 a) b) = lsumQ (fun ka => lsumQ (fun kb => f (ka + kb) + f (Thomson.Sem.dist ka kb)) b) a := by
  unfold mul1 sc1 lsumQ
  rw [List.flatMap_map, List.map_flatMap, sum_flatMap_Q]
  apply congrArg List.sum; apply List.map_congr_left
  intro ea _
  rw [List.map_flatMap, sum_flatMap_Q, ← sum_map_mul_lQ]
  apply congrArg List.sum; apply List.map_congr_left
  intro eb _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

theorem mul1Z_sound {a b : RowZ} {aQ bQ : CS1} {Sa Sb : ℤ}
    (ha : ∀ h : ℕ → ℚ, lsumZ h a = lsumQ h aQ * (Sa : ℚ))
    (hb : ∀ h : ℕ → ℚ, lsumZ h b = lsumQ h bQ * (Sb : ℚ))
    (f : ℕ → ℚ) :
    lsumZ f (mul1Z a b) = lsumQ f (mul1 (sc1 2 aQ) bQ) * ((Sa * Sb : ℤ) : ℚ) := by
  rw [lsumZ_mul1Z, lsumQ_mul1_sc2]
  have hfn : (fun ka => lsumZ (fun kb => f (ka + kb) + f (Thomson.Sem.dist ka kb)) b) =
      (fun ka => lsumQ (fun kb => f (ka + kb) + f (Thomson.Sem.dist ka kb)) bQ * (Sb : ℚ)) := by
    funext ka; exact hb _
  rw [hfn, ha]
  have h2 : lsumQ (fun ka => lsumQ (fun kb => f (ka + kb) + f (Thomson.Sem.dist ka kb)) bQ * (Sb : ℚ)) aQ =
      lsumQ (fun ka => lsumQ (fun kb => f (ka + kb) + f (Thomson.Sem.dist ka kb)) bQ) aQ * (Sb : ℚ) := by
    unfold lsumQ
    rw [← sum_map_mul_rQ]; apply congrArg List.sum; apply List.map_congr_left; intro e _; ring
  rw [h2]; push_cast; ring

def evalUnimomFromTpZ (sc : Scheme) (g : ℕ) (S_uni S_ch S_w S_t : ℤ)
    (ch1_ch w1Z tpZ : RowZ) : Option RowZ :=
  let denom := S_ch * S_w * S_t
  if decide (0 < denom) && (S_uni % denom == 0) then
    let mul_u := S_uni / denom
    let c1 := mul1Z w1Z tpZ
    let rows := c1.map fun e =>
      if e.1 = 1 then scaleRowZ (e.2 * mul_u) ch1_ch
      else scaleRowZ (e.2 * mul_u) [(sc.colT g e.1, S_ch)]
    some (mergeAllZ 12 rows)
  else none

def buildGroupUniLoop (sc : Scheme) (g tmax : ℕ) (S_uni S_ch S_w S_tb : ℤ)
    (ch1_ch tbZ w1Z : RowZ) :
    ℕ → ℕ → ℤ → RowZ → RowZ → ITree RowZ → Option (ITree RowZ)
  | 0, _, _, _, _, ut => some ut
  | rem + 1, t, S_t, p0, p1, ut =>
      let rowOpt : Option RowZ :=
        if t = 0 then some [(0, S_uni)]
        else evalUnimomFromTpZ sc g S_uni S_ch S_w S_t ch1_ch w1Z p0
      match rowOpt with
      | none => none
      | some uRow =>
          ut.setStrict (g * 32 + t) uRow fun ut' =>
            if t < tmax then
              let p2 := mergeRowZ (mul1Z tbZ p1) (scaleRowZ (-(S_tb * S_tb)) p0)
              withStrictInt (S_t * S_tb) fun S_t' =>
                buildGroupUniLoop sc g tmax S_uni S_ch S_w S_tb ch1_ch tbZ w1Z rem (t + 1) S_t' p1 p2 ut'
            else some ut'

def buildAllUniGroups (sc : Scheme) (tmax : ℕ) (S_uni S_ch S_w S_tb : ℤ) :
    ℕ → ITree RowZ → ITree RowZ → Option (ITree RowZ × ITree RowZ)
  | 0, chT, ut => some (chT, ut)
  | gRem + 1, chT, ut =>
      let g := 5 - (gRem + 1)
      match scaleMulRow S_uni 1 (sc.chordRow g 1),
            scaleMulRow S_ch 1 (sc.chordRow g 1),
            scaleMulRow S_tb 1 (sc.tbase g),
            scaleMulRow S_w 1 [(0, (sc.cst g).2.2.1 / 2), (1, (sc.cst g).2.2.2 / 2)] with
      | some ch1_u, some ch1_ch, some tbZ, some w1Z =>
          chT.setStrict g ch1_u fun chT' =>
            match buildGroupUniLoop sc g tmax S_uni S_ch S_w S_tb ch1_ch tbZ w1Z (tmax + 1) 0 1 [(0, 1)] tbZ ut with
            | none => none
            | some ut' => buildAllUniGroups sc tmax S_uni S_ch S_w S_tb gRem chT' ut'
      | _, _, _, _ => none

theorem evalUnimomFromTpZ_sound (sc : Scheme) (g t : ℕ) (ht : t ≠ 0)
    (S_uni S_ch S_w S_t : ℤ) (ch1_ch w1Z tpZ : RowZ)
    (hch1 : ∀ f : ℕ → ℚ, lsumZ f ch1_ch = lsumQ f (sc.chordRow g 1) * (S_ch : ℚ))
    (hw1 : ∀ f : ℕ → ℚ, lsumZ f w1Z = lsumQ f [(0, (sc.cst g).2.2.1 / 2), (1, (sc.cst g).2.2.2 / 2)] * (S_w : ℚ))
    (htp : ∀ f : ℕ → ℚ, lsumZ f tpZ = lsumQ f (sc.tpair g t).1 * (S_t : ℚ))
    {uRow : RowZ} (heval : evalUnimomFromTpZ sc g S_uni S_ch S_w S_t ch1_ch w1Z tpZ = some uRow) :
    ∀ col : ℕ, (coeffZ uRow col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ) := by
  intro col
  unfold evalUnimomFromTpZ at heval
  dsimp only at heval
  split_ifs at heval with hdvd
  simp only [Option.some.injEq] at heval; subst heval
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdvd
  have hmul : (S_ch * S_w * S_t) * (S_uni / (S_ch * S_w * S_t)) = S_uni :=
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd.2)
  set mul_u := S_uni / (S_ch * S_w * S_t)
  set fcol : ℕ → ℚ := fun c => if c = col then 1 else 0
  rw [coeffZ_eq_lsumZ, coeffQ_eq_lsumQ]
  unfold Scheme.unimomRow
  rw [if_neg ht, lsumQ_nrmR, lsumQ_rlin, List.map_map, lsumZ_mergeAllZ, List.map_map]
  have hch_all : ∀ a : ℕ, lsumZ fcol (if a = 1 then ch1_ch else [(sc.colT g a, S_ch)]) =
      lsumQ fcol (sc.chordRow g a) * (S_ch : ℚ) := by
    intro a
    by_cases ha : a = 1
    · subst ha; rw [if_pos rfl, hch1]
    · rw [if_neg ha]
      unfold Scheme.chordRow
      rw [if_neg ha]
      simp only [lsumZ, lsumQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      ring
  have hsum1 : ((mul1Z w1Z tpZ).map (lsumZ fcol ∘ fun e =>
      if e.1 = 1 then scaleRowZ (e.2 * mul_u) ch1_ch else scaleRowZ (e.2 * mul_u) [(sc.colT g e.1, S_ch)])).sum =
      ((mul_u : ℚ) * (S_ch : ℚ)) * lsumZ (fun a => lsumQ fcol (sc.chordRow g a)) (mul1Z w1Z tpZ) := by
    conv_rhs => unfold lsumZ
    rw [← sum_map_mul_lQ]
    apply congrArg List.sum; apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    have hbr : (if e.1 = 1 then scaleRowZ (e.2 * mul_u) ch1_ch else scaleRowZ (e.2 * mul_u) [(sc.colT g e.1, S_ch)]) =
        scaleRowZ (e.2 * mul_u) (if e.1 = 1 then ch1_ch else [(sc.colT g e.1, S_ch)]) := by
      split_ifs <;> rfl
    rw [hbr, lsumZ_scaleRowZ, hch_all e.1]
    push_cast; ring
  rw [hsum1, mul1Z_sound hw1 htp]
  have hsc2 : sc1 2 [(0, (sc.cst g).2.2.1 / 2), (1, (sc.cst g).2.2.2 / 2)] =
      [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] := by
    simp only [sc1, List.map_cons, List.map_nil]
    congr 1
    · ext; simp; ring
    · congr 1; ext; simp; ring
  rw [hsc2]
  have hrhs : ((nrm1 (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sc.tpair g t).1)).map
      ((fun t => t.1 * lsumQ (fun c => if c = col then 1 else 0) t.2) ∘ fun e => (e.2, sc.chordRow g e.1))).sum =
      lsumQ (fun a => lsumQ fcol (sc.chordRow g a))
        (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sc.tpair g t).1) := by
    change lsumQ (fun a => lsumQ fcol (sc.chordRow g a)) (nrm1 _) = _
    exact lsumQ_nrm1 _ _
  rw [hrhs]
  calc ((mul_u : ℚ) * (S_ch : ℚ)) *
          (lsumQ (fun a => lsumQ fcol (sc.chordRow g a))
            (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sc.tpair g t).1) *
            ((S_w * S_t : ℤ) : ℚ))
      = lsumQ (fun a => lsumQ fcol (sc.chordRow g a))
          (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sc.tpair g t).1) *
          ((((S_ch * S_w * S_t) * mul_u : ℤ)) : ℚ) := by push_cast; ring
    _ = lsumQ (fun a => lsumQ fcol (sc.chordRow g a))
          (mul1 [(0, (sc.cst g).2.2.1), (1, (sc.cst g).2.2.2)] (sc.tpair g t).1) * (S_uni : ℚ) := by
          rw [hmul]

theorem buildGroupUniLoop_sound (sc : Scheme) (g tmax : ℕ) (htmax : tmax < 32)
    (S_uni S_ch S_w S_tb : ℤ) (ch1_ch tbZ w1Z : RowZ)
    (hch1 : ∀ f : ℕ → ℚ, lsumZ f ch1_ch = lsumQ f (sc.chordRow g 1) * (S_ch : ℚ))
    (htb : ∀ f : ℕ → ℚ, lsumZ f tbZ = lsumQ f (sc.tbase g) * (S_tb : ℚ))
    (hw1 : ∀ f : ℕ → ℚ, lsumZ f w1Z = lsumQ f [(0, (sc.cst g).2.2.1 / 2), (1, (sc.cst g).2.2.2 / 2)] * (S_w : ℚ)) :
    ∀ (rem t : ℕ) (S_t : ℤ) (p0 p1 : RowZ) (ut utOut : ITree RowZ),
    t + rem = tmax + 1 →
    (∀ f : ℕ → ℚ, lsumZ f p0 = lsumQ f (sc.tpair g t).1 * (S_t : ℚ)) →
    (∀ f : ℕ → ℚ, lsumZ f p1 = lsumQ f (sc.tpair g t).2 * ((S_t * S_tb : ℤ) : ℚ)) →
    buildGroupUniLoop sc g tmax S_uni S_ch S_w S_tb ch1_ch tbZ w1Z rem t S_t p0 p1 ut = some utOut →
    (∀ g' t', t' < 32 → g' ≠ g → utOut.getOpt (g' * 32 + t') = ut.getOpt (g' * 32 + t')) ∧
    (∀ t' < t, utOut.getOpt (g * 32 + t') = ut.getOpt (g * 32 + t')) ∧
    (∀ t', t ≤ t' → t' ≤ tmax → ∃ r : RowZ, utOut.getOpt (g * 32 + t') = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t') col * (S_uni : ℚ))
  | 0, t, _, _, _, ut, utOut, htr, _, _, h => by
      simp only [buildGroupUniLoop, Option.some.injEq] at h; subst h
      exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | rem + 1, t, S_t, p0, p1, ut, utOut, htr, hp0, hp1, h => by
      simp only [buildGroupUniLoop] at h
      set rowOpt : Option RowZ := if t = 0 then some [(0, S_uni)]
        else evalUnimomFromTpZ sc g S_uni S_ch S_w S_t ch1_ch w1Z p0
      cases hr : rowOpt with
      | none => simp [hr] at h
      | some uRow =>
          rw [hr] at h; dsimp only at h; rw [ITree.setStrict_eq] at h
          have huRow : ∀ col : ℕ, (coeffZ uRow col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ) := by
            by_cases ht0 : t = 0
            · subst ht0
              simp only [rowOpt, ↓reduceIte, Option.some.injEq] at hr; subst hr
              intro col; unfold Scheme.unimomRow
              simp only [↓reduceIte, coeffZ, coeffQ]
              by_cases hc : 0 = col <;> simp [hc]
            · simp only [rowOpt, if_neg ht0] at hr
              exact evalUnimomFromTpZ_sound sc g t ht0 S_uni S_ch S_w S_t ch1_ch w1Z p0 hch1 hw1 hp0 hr
          by_cases hlt : t < tmax
          · rw [if_pos hlt, withStrictInt_eq] at h
            have hp2 : ∀ f : ℕ → ℚ, lsumZ f (mergeRowZ (mul1Z tbZ p1) (scaleRowZ (-(S_tb * S_tb)) p0)) =
                lsumQ f (sc.tpair g (t + 1)).2 * (((S_t * S_tb) * S_tb : ℤ) : ℚ) := by
              intro f
              simp only [Scheme.tpair, lsumQ_nrm1, lsumQ_append, lsumQ_sc1]
              rw [lsumZ_mergeRowZ, mul1Z_sound htb hp1, lsumZ_scaleRowZ, hp0]
              push_cast; ring
            obtain ⟨hother, hprev, hcur⟩ := buildGroupUniLoop_sound sc g tmax htmax S_uni S_ch S_w S_tb
              ch1_ch tbZ w1Z hch1 htb hw1 rem (t + 1) (S_t * S_tb) p1 _ (ut.set (g * 32 + t) uRow) utOut
              (by omega) (by simpa [Scheme.tpair] using hp1) hp2 h
            refine ⟨?_, ?_, ?_⟩
            · intro g' t' ht' hg'
              rw [hother g' t' ht' hg', ITree.getOpt_set, if_neg (by omega)]
            · intro t' ht'
              rw [hprev t' (by omega), ITree.getOpt_set, if_neg (by omega)]
            · intro t' htt' htmax'
              by_cases heq : t' = t
              · subst t'
                rw [hprev t (by omega), ITree.getOpt_set, if_pos rfl]
                exact ⟨uRow, rfl, huRow⟩
              · exact hcur t' (by omega) htmax'
          · rw [if_neg hlt, Option.some.injEq] at h; subst h
            have ht_eq : t = tmax := by omega
            subst t
            refine ⟨?_, ?_, ?_⟩
            · intro g' t' ht' hg'
              rw [ITree.getOpt_set, if_neg (by omega)]
            · intro t' ht'
              rw [ITree.getOpt_set, if_neg (by omega)]
            · intro t' htt' htmax'
              have : t' = tmax := by omega
              subst t'
              rw [ITree.getOpt_set, if_pos rfl]
              exact ⟨uRow, rfl, huRow⟩

theorem buildAllUniGroups_sound (sc : Scheme) (tmax : ℕ) (htmax : tmax < 32)
    (S_uni S_ch S_w S_tb : ℤ) :
    ∀ (gRem : ℕ) (chT ut chOut utOut : ITree RowZ),
    gRem ≤ 5 →
    (∀ g < 5 - gRem, ∃ r : RowZ, chT.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ)) →
    (∀ g < 5 - gRem, ∀ t ≤ tmax, ∃ r : RowZ, ut.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ)) →
    buildAllUniGroups sc tmax S_uni S_ch S_w S_tb gRem chT ut = some (chOut, utOut) →
    (∀ g < 5, ∃ r : RowZ, chOut.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ)) ∧
    (∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, utOut.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
  | 0, chT, ut, chOut, utOut, _, hch, hut, h => by
      simp only [buildAllUniGroups, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hch, hut⟩
  | gRem + 1, chT, ut, chOut, utOut, hle, hch, hut, h => by
      simp only [buildAllUniGroups] at h
      set g := 5 - (gRem + 1)
      cases hc1 : scaleMulRow S_uni 1 (sc.chordRow g 1) with
      | none => simp [hc1] at h
      | some ch1_u =>
      rw [hc1] at h
      cases hc2 : scaleMulRow S_ch 1 (sc.chordRow g 1) with
      | none => simp [hc2] at h
      | some ch1_ch =>
      rw [hc2] at h
      cases htb : scaleMulRow S_tb 1 (sc.tbase g) with
      | none => simp [htb] at h
      | some tbZ =>
      rw [htb] at h
      cases hw1 : scaleMulRow S_w 1 [(0, (sc.cst g).2.2.1 / 2), (1, (sc.cst g).2.2.2 / 2)] with
      | none => simp [hw1] at h
      | some w1Z =>
      rw [hw1] at h; dsimp only at h; rw [ITree.setStrict_eq] at h
      cases hloop : buildGroupUniLoop sc g tmax S_uni S_ch S_w S_tb ch1_ch tbZ w1Z (tmax + 1) 0 1 [(0, 1)] tbZ ut with
      | none => simp [hloop] at h
      | some ut' =>
      rw [hloop] at h
      dsimp only at h
      have h0Z : ∀ f : ℕ → ℚ, lsumZ f [(0, (1 : ℤ))] = lsumQ f (sc.tpair g 0).1 * ((1 : ℤ) : ℚ) := by
        intro f; simp [Scheme.tpair, lsumZ, lsumQ]
      have h1Z : ∀ f : ℕ → ℚ, lsumZ f tbZ = lsumQ f (sc.tpair g 0).2 * (((1 * S_tb : ℤ)) : ℚ) := by
        intro f; simpa [Scheme.tpair] using scaleRow1_lsumZ htb f
      obtain ⟨hother, _, hcur⟩ := buildGroupUniLoop_sound sc g tmax htmax S_uni S_ch S_w S_tb ch1_ch tbZ w1Z
        (scaleRow1_lsumZ hc2) (scaleRow1_lsumZ htb) (scaleRow1_lsumZ hw1)
        (tmax + 1) 0 1 [(0, 1)] tbZ ut ut' (by omega) h0Z h1Z hloop
      have hch' : ∀ g' < 5 - gRem, ∃ r : RowZ, (chT.set g ch1_u).getOpt g' = some r ∧
          ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g' 1) col * (S_uni : ℚ) := by
        intro g' hg'
        rw [ITree.getOpt_set]
        by_cases heq : g' = g
        · subst heq; rw [if_pos rfl]
          refine ⟨ch1_u, rfl, fun col => ?_⟩
          rw [coeffZ_eq_lsumZ, coeffQ_eq_lsumQ]
          exact scaleRow1_lsumZ hc1 _
        · rw [if_neg heq]; exact hch g' (by omega)
      have hut' : ∀ g' < 5 - gRem, ∀ t ≤ tmax, ∃ r : RowZ, ut'.getOpt (g' * 32 + t) = some r ∧
          ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g' t) col * (S_uni : ℚ) := by
        intro g' hg' t ht
        by_cases heq : g' = g
        · subst heq; exact hcur t (by omega) ht
        · rw [hother g' t (by omega) heq]; exact hut g' (by omega) t ht
      exact buildAllUniGroups_sound sc tmax htmax S_uni S_ch S_w S_tb gRem (chT.set g ch1_u) ut' chOut utOut
        (by omega) hch' hut' h

/-! #### 4.5.3 O(1) Pure-`ℤ` `mom3FastZ` & `CS3Z` Multiplication (`mul3Z`) -/

def scMomFastZ (sc : Scheme) (tmax : ℕ) (S_uni : ℤ) (ch1Tree uniTree : ITree RowZ)
    (st : ℕ) (k : K3) : Option RowZ :=
  if sc.ng ≤ st then
    let g := st - sc.ng
    if g < 5 then
      if k.1 = 1 then ch1Tree.getOpt g
      else some [(sc.colT g k.1, S_uni)]
    else none
  else if sc.isG.getD st false then
    if st < 5 && decide (k.1 ≤ tmax) then uniTree.getOpt (st * 32 + k.1) else none
  else if k.1 + k.2.1 = 0 then
    if st < 5 && decide (k.2.2 ≤ tmax) then uniTree.getOpt (st * 32 + k.2.2) else none
  else if k.2.1 + k.2.2 = 0 then
    let pa := sc.pa.getD st 0
    if pa < 5 && decide (k.1 ≤ tmax) then uniTree.getOpt (pa * 32 + k.1) else none
  else if k.1 + k.2.2 = 0 then
    let pb := sc.pb.getD st 0
    if pb < 5 && decide (k.2.1 ≤ tmax) then uniTree.getOpt (pb * 32 + k.2.1) else none
  else
    let k' := if sc.sy.getD st false && decide (k.2.1 < k.1) then (k.2.1, k.1, k.2.2) else k
    some [(sc.colM st k', S_uni)]

def mom3FastZ (sc : Scheme) (nt tmax : ℕ) (S_uni : ℤ) (ch1Tree uniTree : ITree RowZ)
    (st : ℕ) (k : K3) : Option RowZ :=
  if st < 10 then
    if st = 2 && decide (0 < k.2.1) then
      match scMomFastZ sc tmax S_uni ch1Tree uniTree 2 (k.1 + k.2.1, 0, k.2.2),
            scMomFastZ sc tmax S_uni ch1Tree uniTree 2 (Thomson.Sem.dist k.1 k.2.1, 0, k.2.2) with
      | some r1, some r2 => some (mergeRowZ r1 r2)
      | _, _ => none
    else
      match scMomFastZ sc tmax S_uni ch1Tree uniTree st k with
      | some r => some (scaleRowZ 2 r)
      | none => none
  else
    let tg := st - 10
    if k.1 + k.2.1 + k.2.2 = 0 then some [(0, 2 * S_uni)]
    else if k.2.1 + k.2.2 = 0 then
      let eg := edgeG tg 0
      if eg < 5 && decide (k.1 ≤ tmax) then
        match uniTree.getOpt (eg * 32 + k.1) with | some r => some (scaleRowZ 2 r) | none => none
      else none
    else if k.1 + k.2.2 = 0 then
      let eg := edgeG tg 1
      if eg < 5 && decide (k.2.1 ≤ tmax) then
        match uniTree.getOpt (eg * 32 + k.2.1) with | some r => some (scaleRowZ 2 r) | none => none
      else none
    else if k.1 + k.2.1 = 0 then
      let eg := edgeG tg 2
      if eg < 5 && decide (k.2.2 ≤ tmax) then
        match uniTree.getOpt (eg * 32 + k.2.2) with | some r => some (scaleRowZ 2 r) | none => none
      else none
    else
      some [(colTr sc nt tg (canonTr tg k), 2 * S_uni)]

theorem scMomFastZ_sound {sc : Scheme} {tmax : ℕ} {S_uni : ℤ} {ch1Tree uniTree : ITree RowZ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    {st : ℕ} {k : K3} {rz : RowZ}
    (h : scMomFastZ sc tmax S_uni ch1Tree uniTree st k = some rz) (col : ℕ) :
    (coeffZ rz col : ℚ) = coeffQ (sc.mom st k) col * (S_uni : ℚ) := by
  unfold scMomFastZ at h
  unfold Scheme.mom
  by_cases h1 : sc.ng ≤ st
  · rw [if_pos h1] at h ⊢
    dsimp only at h
    split_ifs at h with hg hk1
    · obtain ⟨r, hr, hspec⟩ := hch (st - sc.ng) hg
      rw [hr, Option.some.injEq] at h; subst h
      unfold Scheme.chordRow; rw [if_pos hk1]
      simpa [Scheme.chordRow, hk1] using hspec col
    · simp only [Option.some.injEq] at h; subst h
      unfold Scheme.chordRow; rw [if_neg hk1]
      simp only [coeffZ, coeffQ]; by_cases hc : sc.colT (st - sc.ng) k.1 = col <;> simp [hc]
  · rw [if_neg h1] at h ⊢
    by_cases h2 : sc.isG.getD st false = true
    · rw [if_pos h2] at h ⊢
      split_ifs at h with hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨r, hr, hspec⟩ := hut st hb.1 k.1 hb.2
      rw [hr, Option.some.injEq] at h; subst h; exact hspec col
    · rw [if_neg h2] at h ⊢
      by_cases h3 : k.1 + k.2.1 = 0
      · rw [if_pos h3] at h ⊢
        split_ifs at h with hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨r, hr, hspec⟩ := hut st hb.1 k.2.2 hb.2
        rw [hr, Option.some.injEq] at h; subst h; exact hspec col
      · rw [if_neg h3] at h ⊢
        by_cases h4 : k.2.1 + k.2.2 = 0
        · rw [if_pos h4] at h ⊢
          dsimp only at h
          split_ifs at h with hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨r, hr, hspec⟩ := hut (sc.pa.getD st 0) hb.1 k.1 hb.2
          rw [hr, Option.some.injEq] at h; subst h; exact hspec col
        · rw [if_neg h4] at h ⊢
          by_cases h5 : k.1 + k.2.2 = 0
          · rw [if_pos h5] at h ⊢
            dsimp only at h
            split_ifs at h with hb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            obtain ⟨r, hr, hspec⟩ := hut (sc.pb.getD st 0) hb.1 k.2.1 hb.2
            rw [hr, Option.some.injEq] at h; subst h; exact hspec col
          · rw [if_neg h5] at h ⊢
            simp only [Option.some.injEq] at h; subst h
            simp only [coeffZ, coeffQ]
            split_ifs <;> simp

theorem mom3FastZ_sound {sc : Scheme} {nt tmax : ℕ} {S_uni : ℤ} {ch1Tree uniTree : ITree RowZ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    {st : ℕ} {k : K3} {rz : RowZ}
    (h : mom3FastZ sc nt tmax S_uni ch1Tree uniTree st k = some rz) (col : ℕ) :
    (coeffZ rz col : ℚ) = coeffQ (mom3 sc nt st k) col * (((2 * S_uni : ℤ)) : ℚ) := by
  unfold mom3FastZ at h
  unfold mom3
  by_cases h10 : st < 10
  · rw [if_pos h10] at h ⊢
    by_cases hst2 : (st = 2 && decide (0 < k.2.1)) = true
    · rw [if_pos hst2] at h ⊢
      cases hr1 : scMomFastZ sc tmax S_uni ch1Tree uniTree 2 (k.1 + k.2.1, 0, k.2.2) with
      | none => simp [hr1] at h
      | some r1 =>
      rw [hr1] at h
      cases hr2 : scMomFastZ sc tmax S_uni ch1Tree uniTree 2 (dist k.1 k.2.1, 0, k.2.2) with
      | none => simp [hr2] at h
      | some r2 =>
      rw [hr2, Option.some.injEq] at h; subst h
      rw [coeffZ_mergeRowZ, Int.cast_add, scMomFastZ_sound hch hut hr1, scMomFastZ_sound hch hut hr2,
        coeffQ_nrmR, coeffQ_rlin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast; ring
    · rw [if_neg hst2] at h ⊢
      cases hr : scMomFastZ sc tmax S_uni ch1Tree uniTree st k with
      | none => simp [hr] at h
      | some r =>
      rw [hr, Option.some.injEq] at h; subst h
      rw [coeffZ_scaleRowZ, Int.cast_mul, scMomFastZ_sound hch hut hr]
      push_cast; ring
  · rw [if_neg h10] at h ⊢
    dsimp only at h ⊢
    by_cases ha0 : k.1 + k.2.1 + k.2.2 = 0
    · rw [if_pos ha0] at h ⊢
      simp only [Option.some.injEq] at h; subst h
      simp only [coeffZ, coeffQ]; by_cases hc : 0 = col <;> simp [hc]
    · rw [if_neg ha0] at h ⊢
      by_cases hb0 : k.2.1 + k.2.2 = 0
      · rw [if_pos hb0] at h ⊢
        split_ifs at h with hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨r, hr, hspec⟩ := hut (edgeG (st - 10) 0) hb.1 k.1 hb.2
        rw [hr, Option.some.injEq] at h; subst h
        rw [coeffZ_scaleRowZ, Int.cast_mul, hspec col]; push_cast; ring
      · rw [if_neg hb0] at h ⊢
        by_cases hc0 : k.1 + k.2.2 = 0
        · rw [if_pos hc0] at h ⊢
          split_ifs at h with hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨r, hr, hspec⟩ := hut (edgeG (st - 10) 1) hb.1 k.2.1 hb.2
          rw [hr, Option.some.injEq] at h; subst h
          rw [coeffZ_scaleRowZ, Int.cast_mul, hspec col]; push_cast; ring
        · rw [if_neg hc0] at h ⊢
          by_cases hd0 : k.1 + k.2.1 = 0
          · rw [if_pos hd0] at h ⊢
            split_ifs at h with hb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            obtain ⟨r, hr, hspec⟩ := hut (edgeG (st - 10) 2) hb.1 k.2.2 hb.2
            rw [hr, Option.some.injEq] at h; subst h
            rw [coeffZ_scaleRowZ, Int.cast_mul, hspec col]; push_cast; ring
          · rw [if_neg hd0] at h ⊢
            simp only [Option.some.injEq] at h; subst h
            simp only [coeffZ, coeffQ]
            by_cases hc : colTr sc nt (st - 10) (canonTr (st - 10) k) = col <;> simp [hc]

/-! #### 4.5.4 Pure-`ℤ` `CS3Z` Algebra (`mul3Z`, `scaleCS3`) & `evalPartsZ` -/

abbrev CS3Z := List (K3 × ℤ)

def lsum3Z (f : K3 → ℚ) (pz : CS3Z) : ℚ :=
  (pz.map fun e => (e.2 : ℚ) * f e.1).sum

def merge3ZStep (ka : K3) (va : ℤ) (as : CS3Z) (recAs : CS3Z → CS3Z → CS3Z) : CS3Z → CS3Z → CS3Z
  | [], acc => List.reverseAux acc ((ka, va) :: as)
  | (kb, vb) :: bs, acc =>
      if lt3 ka kb then recAs ((kb, vb) :: bs) ((ka, va) :: acc)
      else if ka = kb then
        withStrictInt (va + vb) fun s =>
          if s == 0 then recAs bs acc
          else recAs bs ((ka, s) :: acc)
      else merge3ZStep ka va as recAs bs ((kb, vb) :: acc)

def merge3ZAux : CS3Z → CS3Z → CS3Z → CS3Z
  | [], b, acc => List.reverseAux acc b
  | (ka, va) :: as, b, acc => merge3ZStep ka va as (merge3ZAux as) b acc

def merge3Z (a b : CS3Z) : CS3Z := merge3ZAux a b []

def mergePairs3Z : List CS3Z → List CS3Z → List CS3Z
  | [], acc => acc.reverse
  | [p], acc => (p :: acc).reverse
  | p1 :: p2 :: rest, acc => mergePairs3Z rest (merge3Z p1 p2 :: acc)

def mergeAll3Z : ℕ → List CS3Z → CS3Z
  | _, [] => []
  | _, [p] => p
  | 0, p :: ps => ps.foldl merge3Z p
  | fuel + 1, ps => mergeAll3Z fuel (mergePairs3Z ps [])

theorem lsum3Z_reverseAux (f : K3 → ℚ) : ∀ a b : CS3Z,
    lsum3Z f (List.reverseAux a b) = lsum3Z f a + lsum3Z f b
  | [], b => by simp [List.reverseAux, lsum3Z]
  | e :: a, b => by
      rw [List.reverseAux, lsum3Z_reverseAux f a (e :: b)]
      simp only [lsum3Z, List.map_cons, List.sum_cons]; ring

theorem lsum3Z_merge3ZAux (f : K3 → ℚ) : ∀ a b acc : CS3Z,
    lsum3Z f (merge3ZAux a b acc) = lsum3Z f acc + lsum3Z f a + lsum3Z f b := by
  intro a
  induction a with
  | nil =>
    intro b acc
    simp only [merge3ZAux]; rw [lsum3Z_reverseAux]; simp only [lsum3Z, List.map_nil, List.sum_nil]; ring
  | cons ea as iha =>
    obtain ⟨ka, va⟩ := ea
    intro b
    induction b with
    | nil =>
      intro acc
      simp only [merge3ZAux, merge3ZStep]; rw [lsum3Z_reverseAux]; simp only [lsum3Z, List.map_nil, List.sum_nil]; ring
    | cons eb bs ihb =>
      obtain ⟨kb, vb⟩ := eb
      intro acc
      simp only [merge3ZAux, merge3ZStep]
      by_cases hlt : lt3 ka kb = true
      · rw [if_pos hlt, iha ((kb, vb) :: bs) ((ka, va) :: acc)]
        simp only [lsum3Z, List.map_cons, List.sum_cons]; ring
      · rw [if_neg hlt]
        by_cases heq : ka = kb
        · subst heq; rw [if_pos rfl, withStrictInt_eq]
          split_ifs with hs0
          · have hs : va + vb = 0 := beq_iff_eq.mp hs0
            have hsQ : (va : ℚ) + (vb : ℚ) = 0 := by exact_mod_cast hs
            rw [iha bs acc]
            simp only [lsum3Z, List.map_cons, List.sum_cons]
            linear_combination -hsQ * f ka
          · rw [iha bs ((ka, va + vb) :: acc)]
            simp only [lsum3Z, List.map_cons, List.sum_cons, Int.cast_add]; ring
        · rw [if_neg heq]
          change lsum3Z f (merge3ZAux ((ka, va) :: as) bs ((kb, vb) :: acc)) = _
          rw [ihb ((kb, vb) :: acc)]
          simp only [lsum3Z, List.map_cons, List.sum_cons]; ring

theorem lsum3Z_merge3Z (f : K3 → ℚ) (a b : CS3Z) :
    lsum3Z f (merge3Z a b) = lsum3Z f a + lsum3Z f b := by
  unfold merge3Z; rw [lsum3Z_merge3ZAux]; simp [lsum3Z]

theorem lsum3Z_mergePairs3Z (f : K3 → ℚ) : ∀ ps acc : List CS3Z,
    ((mergePairs3Z ps acc).map (lsum3Z f)).sum = (acc.map (lsum3Z f)).sum + (ps.map (lsum3Z f)).sum
  | [], acc => by simp [mergePairs3Z]
  | [p], acc => by simp [mergePairs3Z]
  | p1 :: p2 :: rest, acc => by
      simp only [mergePairs3Z, lsum3Z_mergePairs3Z f rest (merge3Z p1 p2 :: acc),
        List.map_cons, List.sum_cons, lsum3Z_merge3Z]; ring

theorem lsum3Z_foldl (f : K3 → ℚ) : ∀ (ps : List CS3Z) (p : CS3Z),
    lsum3Z f (ps.foldl merge3Z p) = lsum3Z f p + (ps.map (lsum3Z f)).sum
  | [], p => by simp
  | x :: ps, p => by
      simp only [List.foldl_cons, lsum3Z_foldl f ps (merge3Z p x),
        lsum3Z_merge3Z, List.map_cons, List.sum_cons]; ring

theorem lsum3Z_mergeAll3Z (f : K3 → ℚ) : ∀ (fuel : ℕ) (ps : List CS3Z),
    lsum3Z f (mergeAll3Z fuel ps) = (ps.map (lsum3Z f)).sum
  | _, [] => by simp [mergeAll3Z, lsum3Z]
  | _, [p] => by simp [mergeAll3Z]
  | 0, p1 :: p2 :: rest => by
      show lsum3Z f ((p2 :: rest).foldl merge3Z p1) = _
      rw [lsum3Z_foldl]; simp
  | fuel + 1, p1 :: p2 :: rest => by
      show lsum3Z f (mergeAll3Z fuel (mergePairs3Z (p1 :: p2 :: rest) [])) = _
      rw [lsum3Z_mergeAll3Z f fuel, lsum3Z_mergePairs3Z]; simp

def mul3TermZ (ea eb : K3 × ℤ) : CS3Z :=
  withStrictInt (ea.2 * eb.2) fun v =>
    if v == 0 then []
    else mergeAll3Z 4 ((pr3Keys ea.1 eb.1).map fun k => [(k, v)])

def mul3Z (a b : CS3Z) : CS3Z :=
  mergeAll3Z 12 (a.flatMap fun ea => b.map fun eb => mul3TermZ ea eb)

theorem lsum3Z_mul3Z (f : K3 → ℚ) (a b : CS3Z) :
    lsum3Z f (mul3Z a b) = lsum3Z (fun ka => lsum3Z (fun kb => ((pr3Keys ka kb).map f).sum) b) a := by
  unfold mul3Z
  rw [lsum3Z_mergeAll3Z, List.map_flatMap, sum_flatMap_Q]
  conv_rhs => unfold lsum3Z
  apply congrArg List.sum; apply List.map_congr_left
  intro ea _
  rw [List.map_map]
  conv_rhs => unfold lsum3Z; rw [← sum_map_mul_lQ]
  apply congrArg List.sum; apply List.map_congr_left
  intro eb _
  simp only [Function.comp_apply, mul3TermZ, withStrictInt_eq]
  split_ifs with hv
  · have hv0 : ea.2 * eb.2 = 0 := beq_iff_eq.mp hv
    have hvQ : (ea.2 : ℚ) * (eb.2 : ℚ) = 0 := by exact_mod_cast hv0
    simp [lsum3Z, ← mul_assoc, hvQ]
  · rw [lsum3Z_mergeAll3Z, List.map_map]
    have h1 : ((pr3Keys ea.1 eb.1).map (lsum3Z f ∘ fun k => [(k, ea.2 * eb.2)])).sum =
        ((ea.2 : ℚ) * (eb.2 : ℚ)) * ((pr3Keys ea.1 eb.1).map f).sum := by
      rw [← sum_map_mul_lQ]
      apply congrArg List.sum; apply List.map_congr_left
      intro k _; simp only [Function.comp_apply, lsum3Z, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Int.cast_mul]
    rw [h1]; ring

theorem lsumQ_mul3 (f : K3 → ℚ) (a b : CS3) :
    lsumQ f (mul3 a b) * 8 = lsumQ (fun ka => lsumQ (fun kb => ((pr3Keys ka kb).map f).sum) b) a := by
  unfold mul3 lsumQ
  rw [ ← sum_map_mul_rQ, List.map_flatMap, sum_flatMap_Q]
  apply congrArg List.sum; apply List.map_congr_left
  intro ea _
  rw [List.map_flatMap, sum_flatMap_Q, ← sum_map_mul_lQ]
  apply congrArg List.sum; apply List.map_congr_left
  intro eb _
  have hpr : ((pr3 ea.1 eb.1 (ea.2 * eb.2 / 8)).map fun e => e.2 * f e.1 * 8).sum =
      ea.2 * (eb.2 * ((pr3Keys ea.1 eb.1).map f).sum) := by
    unfold pr3 pr3Keys
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  exact hpr

theorem mul3Z_sound {a b : CS3Z} {aQ bQ : CS3} {Sa Sb : ℤ}
    (ha : ∀ h : K3 → ℚ, lsum3Z h a = lsumQ h aQ * (Sa : ℚ))
    (hb : ∀ h : K3 → ℚ, lsum3Z h b = lsumQ h bQ * (Sb : ℚ))
    (f : K3 → ℚ) :
    lsum3Z f (mul3Z a b) = lsumQ f (mul3 aQ bQ) * (((8 * Sa * Sb : ℤ)) : ℚ) := by
  rw [lsum3Z_mul3Z]
  have hfn : (fun ka => lsum3Z (fun kb => ((pr3Keys ka kb).map f).sum) b) =
      (fun ka => lsumQ (fun kb => ((pr3Keys ka kb).map f).sum) bQ * (Sb : ℚ)) := by
    funext ka; exact hb _
  rw [hfn, ha]
  have h2 : lsumQ (fun ka => lsumQ (fun kb => ((pr3Keys ka kb).map f).sum) bQ * (Sb : ℚ)) aQ =
      lsumQ (fun ka => lsumQ (fun kb => ((pr3Keys ka kb).map f).sum) bQ) aQ * (Sb : ℚ) := by
    unfold lsumQ
    rw [← sum_map_mul_rQ]; apply congrArg List.sum; apply List.map_congr_left; intro e _; ring
  rw [h2, ← lsumQ_mul3]
  push_cast; ring

def scaleCS3Aux (S : ℤ) : CS3 → CS3Z → Option CS3Z
  | [], acc => some acc.reverse
  | (k, q) :: rest, acc =>
      match scaleQ S q with
      | none => none
      | some m =>
          withStrictK3 k fun k' =>
            withStrictInt m fun m' =>
              if m' == 0 then scaleCS3Aux S rest acc
              else scaleCS3Aux S rest ((k', m') :: acc)

def scaleCS3 (S : ℤ) (p : CS3) : Option CS3Z := scaleCS3Aux S p []

theorem scaleCS3Aux_sound (S : ℤ) (f : K3 → ℚ) : ∀ (p : CS3) (acc pz : CS3Z),
    scaleCS3Aux S p acc = some pz →
    lsum3Z f pz = lsum3Z f acc + lsumQ f p * (S : ℚ)
  | [], acc, pz, h => by
      simp only [scaleCS3Aux, Option.some.injEq] at h; subst h
      change lsum3Z f (List.reverseAux acc []) = _
      rw [lsum3Z_reverseAux]; simp [lsum3Z, lsumQ]
  | (k, q) :: rest, acc, pz, h => by
      simp only [scaleCS3Aux] at h
      cases hs : scaleQ S q with
      | none => simp [hs] at h
      | some m =>
          rw [hs] at h; dsimp only at h; rw [withStrictK3_eq, withStrictInt_eq] at h
          have hm : (m : ℚ) = q * (S : ℚ) := scaleQ_sound hs
          split_ifs at h with hm0
          · have hmz : m = 0 := beq_iff_eq.mp hm0
            have hqS : q * (S : ℚ) = 0 := by rw [← hm, hmz]; simp
            rw [scaleCS3Aux_sound S f rest acc pz h, lsumQ_cons]
            linear_combination -(hqS * f k)
          · rw [scaleCS3Aux_sound S f rest ((k, m) :: acc) pz h]
            simp only [lsum3Z, lsumQ_cons, List.map_cons, List.sum_cons, hm]; ring

theorem scaleCS3_sound {S : ℤ} {p : CS3} {pz : CS3Z}
    (h : scaleCS3 S p = some pz) (f : K3 → ℚ) :
    lsum3Z f pz = lsumQ f p * (S : ℚ) := by
  have := scaleCS3Aux_sound S f p [] pz h
  simpa [lsum3Z] using this

def buildWTreeZ : List CS3 → List ℤ → ℕ → ITree CS3Z → ITree ℤ → Option (ITree CS3Z × ITree ℤ)
  | [], _, _, wt, st => some (wt, st)
  | p :: ps, s :: ss, idx, wt, st =>
      if decide (0 < s) then
        match scaleCS3 s p with
        | none => none
        | some pz =>
            wt.setStrict idx pz fun wt' =>
              st.setStrict idx s fun st' =>
                buildWTreeZ ps ss (idx + 1) wt' st'
      else none
  | _, [], _, _, _ => none

theorem buildWTreeZ_sound (W0 : List CS3) :
    ∀ (ws : List CS3) (ss : List ℤ) (idx : ℕ) (wt : ITree CS3Z) (st : ITree ℤ) (wtOut : ITree CS3Z) (stOut : ITree ℤ),
    (∀ i < idx, ∃ pz s, wt.getOpt i = some pz ∧ st.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W0.getD i []) * (s : ℚ)) →
    (∀ d < ws.length, W0.getD (idx + d) [] = ws.getD d []) →
    buildWTreeZ ws ss idx wt st = some (wtOut, stOut) →
    ∀ i < idx + ws.length, ∃ pz s, wtOut.getOpt i = some pz ∧ stOut.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W0.getD i []) * (s : ℚ)
  | [], _, idx, wt, st, wtOut, stOut, hinv, _, h => by
      simp only [buildWTreeZ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simpa using hinv
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [buildWTreeZ] at h
  | p :: ps, s :: ss, idx, wt, st, wtOut, stOut, hinv, hW, h => by
      simp only [buildWTreeZ] at h
      split_ifs at h with hspos
      rw [decide_eq_true_eq] at hspos
      cases hsc : scaleCS3 s p with
      | none => simp [hsc] at h
      | some pz =>
      rw [hsc] at h; dsimp only at h; rw [ITree.setStrict_eq, ITree.setStrict_eq] at h
      have hp0 : W0.getD idx [] = p := by simpa using hW 0 (by simp)
      have hinv' : ∀ i < idx + 1, ∃ pz' s', (wt.set idx pz).getOpt i = some pz' ∧
          (st.set idx s).getOpt i = some s' ∧ 0 < s' ∧
          ∀ f : K3 → ℚ, lsum3Z f pz' = lsumQ f (W0.getD i []) * (s' : ℚ) := by
        intro i hi
        rw [ITree.getOpt_set, ITree.getOpt_set]
        by_cases hieq : i = idx
        · subst hieq; simp only [↓reduceIte]
          refine ⟨pz, s, rfl, rfl, hspos, fun f => ?_⟩
          rw [hp0]; exact scaleCS3_sound hsc f
        · rw [if_neg hieq, if_neg hieq]; exact hinv i (by omega)
      have hW' : ∀ d < ps.length, W0.getD (idx + 1 + d) [] = ps.getD d [] := by
        intro d hd; have := hW (d + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using this
      have hrec := buildWTreeZ_sound W0 ps ss (idx + 1) (wt.set idx pz) (st.set idx s) wtOut stOut hinv' hW' h
      intro i hi
      exact hrec i (by simp only [List.length_cons] at hi; omega)

def evalOp3Z (sc : Scheme) (nt tmax : ℕ) (S_uni : ℤ) (ch1Tree uniTree : ITree RowZ)
    (st : ℕ) : CS3Z → List RowZ → Option RowZ
  | [], acc => some (mergeAllZ 12 acc)
  | (k, vZ) :: rest, acc =>
      match mom3FastZ sc nt tmax S_uni ch1Tree uniTree st k with
      | none => none
      | some mr => evalOp3Z sc nt tmax S_uni ch1Tree uniTree st rest (scaleRowZ vZ mr :: acc)

def evalPartZ (sc : Scheme) (nt tmax : ℕ) (S_uni D_row : ℤ)
    (ch1Tree uniTree : ITree RowZ) (wTree : ITree CS3Z) (swTree : ITree ℤ) (p : Part) : Option RowZ :=
  if p.c.num == 0 then some []
  else
    match wTree.getOpt p.w, swTree.getOpt p.w with
    | some wz, some sw =>
        let s_op := 128 * S_uni * sw
        if decide (0 < s_op) && (D_row % s_op == 0) then
          match scaleQ (D_row / s_op) p.c with
          | none => none
          | some cZ =>
              let m12 := mul3Z [(p.k1, 1)] [(p.k2, 1)]
              let pz := mul3Z m12 wz
              match evalOp3Z sc nt tmax S_uni ch1Tree uniTree p.g pz [] with
              | none => none
              | some opZ => some (scaleRowZ cZ opZ)
        else none
    | _, _ => none

def evalPartsZAux (sc : Scheme) (nt tmax : ℕ) (S_uni D_row : ℤ)
    (ch1Tree uniTree : ITree RowZ) (wTree : ITree CS3Z) (swTree : ITree ℤ) :
    List Part → List RowZ → Option RowZ
  | [], acc => some (mergeAllZ 12 acc)
  | p :: ps, acc =>
      match evalPartZ sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree p with
      | none => none
      | some rz => evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree ps (rz :: acc)

theorem evalOp3Z_sound {sc : Scheme} {nt tmax : ℕ} {S_uni : ℤ} {ch1Tree uniTree : ITree RowZ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (st : ℕ) : ∀ (pz : CS3Z) (acc : List RowZ) (out : RowZ),
    evalOp3Z sc nt tmax S_uni ch1Tree uniTree st pz acc = some out →
    ∀ col : ℕ, (coeffZ out col : ℚ) =
      ((acc.map fun r => coeffZ r col).sum : ℚ) +
        lsum3Z (fun k => coeffQ (mom3 sc nt st k) col) pz * (((2 * S_uni : ℤ)) : ℚ)
  | [], acc, out, h, col => by
      simp only [evalOp3Z, Option.some.injEq] at h; subst h
      rw [coeffZ_mergeAllZ]; simp [lsum3Z]
  | (k, vZ) :: rest, acc, out, h, col => by
      simp only [evalOp3Z] at h
      cases hm : mom3FastZ sc nt tmax S_uni ch1Tree uniTree st k with
      | none => simp [hm] at h
      | some mr =>
      rw [hm] at h
      rw [evalOp3Z_sound hch hut st rest (scaleRowZ vZ mr :: acc) out h col]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, coeffZ_scaleRowZ, Int.cast_mul,
        mom3FastZ_sound hch hut hm col, lsum3Z]
      ring

theorem evalPartZ_sound {sc : Scheme} {nt tmax : ℕ} {S_uni D_row : ℤ} {W : List CS3}
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none)
    {p : Part} {rz : RowZ}
    (h : evalPartZ sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree p = some rz) (col : ℕ) :
    (coeffZ rz col : ℚ) = p.c * coeffQ (opR (mom3 sc nt p.g) (partE W p)) col * (D_row : ℚ) := by
  unfold evalPartZ at h
  by_cases hc0 : (p.c.num == 0) = true
  · rw [if_pos hc0, Option.some.injEq] at h; subst h
    have hpc : p.c = 0 := Rat.num_eq_zero.mp (beq_iff_eq.mp hc0)
    simp [hpc, coeffZ]
  · rw [if_neg hc0] at h
    have hw_lt : p.w < W.length := by
      by_contra hge
      rw [hW_out p.w (by omega)] at h; simp at h
    obtain ⟨wz, sw, hwz, hsw, _, hwspec⟩ := hW p.w hw_lt
    rw [hwz, hsw] at h
    dsimp only at h
    split_ifs at h with hdvd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdvd
    have hmul : (128 * S_uni * sw) * (D_row / (128 * S_uni * sw)) = D_row :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd.2)
    cases hsc : scaleQ (D_row / (128 * S_uni * sw)) p.c with
    | none => simp [hsc] at h
    | some cZ =>
    rw [hsc] at h; dsimp only at h
    generalize hm12_def : mul3Z [(p.k1, 1)] [(p.k2, 1)] = m12 at h
    generalize hpz_def : mul3Z m12 wz = pz at h
    cases hop : evalOp3Z sc nt tmax S_uni ch1Tree uniTree p.g pz [] with
    | none => simp [hop] at h
    | some opZ =>
    rw [hop, Option.some.injEq] at h; subst h
    have hcQ := scaleQ_sound hsc
    have hopQ := evalOp3Z_sound hch hut p.g pz [] opZ hop col
    simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at hopQ
    have hmono1 : ∀ f : K3 → ℚ, lsum3Z f [(p.k1, 1)] = lsumQ f (mono3 p.k1) * ((1 : ℤ) : ℚ) :=
      fun f => by simp [mono3, lsum3Z, lsumQ]
    have hmono2 : ∀ f : K3 → ℚ, lsum3Z f [(p.k2, 1)] = lsumQ f (mono3 p.k2) * ((1 : ℤ) : ℚ) :=
      fun f => by simp [mono3, lsum3Z, lsumQ]
    have hm12 : ∀ f : K3 → ℚ, lsum3Z f m12 = lsumQ f (nrm3 (mul3 (mono3 p.k1) (mono3 p.k2))) * ((8 : ℤ) : ℚ) := by
      intro f; rw [← hm12_def, lsumQ_nrm3]; simpa using mul3Z_sound hmono1 hmono2 f
    have hpz : ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (partE W p) * (((64 * sw : ℤ)) : ℚ) := by
      intro f
      rw [← hpz_def, mul3Z_sound hm12 hwspec f]
      have hpe : lsumQ f (partE W p) = lsumQ f (mul3 (nrm3 (mul3 (mono3 p.k1) (mono3 p.k2))) (W.getD p.w [])) :=
        lsumQ_nrm3 _ _
      rw [hpe]; push_cast; ring
    have hopR : coeffQ (opR (mom3 sc nt p.g) (partE W p)) col =
        lsumQ (fun k => coeffQ (mom3 sc nt p.g k) col) (partE W p) := by
      rw [coeffQ_eq_lsumQ, lsumQ_opR]
      apply congrArg List.sum; apply List.map_congr_left
      intro e _; dsimp only; rw [← coeffQ_eq_lsumQ]
    rw [coeffZ_scaleRowZ, Int.cast_mul, hcQ, hopQ, hpz, hopR]
    calc (p.c * ((D_row / (128 * S_uni * sw) : ℤ) : ℚ)) *
            (lsumQ (fun k => coeffQ (mom3 sc nt p.g k) col) (partE W p) *
              (((64 * sw : ℤ)) : ℚ) * (((2 * S_uni : ℤ)) : ℚ))
        = p.c * lsumQ (fun k => coeffQ (mom3 sc nt p.g k) col) (partE W p) *
            ((((128 * S_uni * sw) * (D_row / (128 * S_uni * sw)) : ℤ)) : ℚ) := by push_cast; ring
      _ = p.c * lsumQ (fun k => coeffQ (mom3 sc nt p.g k) col) (partE W p) * (D_row : ℚ) := by rw [hmul]

theorem evalPartsZAux_sound {sc : Scheme} {nt tmax : ℕ} {S_uni D_row : ℤ} {W : List CS3}
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none) :
    ∀ (ps : List Part) (acc : List RowZ) (out : RowZ),
    evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree ps acc = some out →
    ∀ col : ℕ, (coeffZ out col : ℚ) =
      ((acc.map fun r => coeffZ r col).sum : ℚ) +
        (ps.map fun p => p.c * coeffQ (opR (mom3 sc nt p.g) (partE W p)) col).sum * (D_row : ℚ)
  | [], acc, out, h, col => by
      simp only [evalPartsZAux, Option.some.injEq] at h; subst h
      rw [coeffZ_mergeAllZ]; simp
  | p :: ps, acc, out, h, col => by
      simp only [evalPartsZAux] at h
      cases hp : evalPartZ sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree p with
      | none => simp [hp] at h
      | some rz =>
      rw [hp] at h
      rw [evalPartsZAux_sound hch hut hW hW_out ps (rz :: acc) out h col]
      simp only [List.map_cons, List.sum_cons, Int.cast_add, evalPartZ_sound hch hut hW hW_out hp col]
      ring

theorem evalEntryRowZ_sound {sc : Scheme} {nt tmax : ℕ} {S_uni D_row : ℤ} {W : List CS3}
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none)
    {ps : List Part} {out : RowZ}
    (h : evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree ps [] = some out) (col : ℕ) :
    (coeffZ out col : ℚ) = coeffQ (entryRow (mom3 sc nt) W ps) col * (D_row : ℚ) := by
  have h1 := evalPartsZAux_sound hch hut hW hW_out ps [] out h col
  simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at h1
  have h2 : coeffQ (entryRow (mom3 sc nt) W ps) col =
      (ps.map fun p => p.c * coeffQ (opR (mom3 sc nt p.g) (partE W p)) col).sum := by
    unfold entryRow
    rw [coeffQ_nrmR, coeffQ_rlin, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_apply]
  rw [h1, h2]

/-! #### 4.5.5 Admissibility & `blkRow` Identity for `mkPB` and `entryRow` -/

theorem insG_sorted (c : ℕ) (v : ℚ) : ∀ {l : Row},
    (l.map Prod.fst).Pairwise (· < ·) → ((insG ltN c v l).map Prod.fst).Pairwise (· < ·)
  | [], _ => by simp [insG]
  | (c', v') :: rest, hl => by
      simp only [List.map_cons, List.pairwise_cons] at hl
      obtain ⟨hall, hrest⟩ := hl
      simp only [insG]
      by_cases h1 : c = c'
      · subst h1; simp only [↓reduceIte, List.map_cons, List.pairwise_cons]; exact ⟨hall, hrest⟩
      · rw [if_neg h1]
        by_cases h2 : ltN c c' = true
        · rw [if_pos h2]
          have hlt : c < c' := of_decide_eq_true h2
          simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
          refine ⟨?_, hall, hrest⟩
          intro x hx; rcases hx with rfl | hx'
          · exact hlt
          · exact Nat.lt_trans hlt (hall x hx')
        · rw [if_neg h2]
          have hgt : c' < c := by simp only [ltN, decide_eq_true_eq] at h2; omega
          simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, insG_sorted c v hrest⟩
          intro x hx
          rcases (mem_insG_fst ltN c v rest x).mp hx with rfl | hx'
          · exact hgt
          · exact hall x hx'

theorem mergeG_sorted : ∀ (a : Row) {b : Row},
    (b.map Prod.fst).Pairwise (· < ·) → ((mergeG ltN a b).map Prod.fst).Pairwise (· < ·)
  | [], _, hb => hb
  | e :: a, _, hb => insG_sorted e.1 e.2 (mergeG_sorted a hb)

theorem normG_sorted : ∀ (d : ℕ) (r : Row), ((normG ltN d r).map Prod.fst).Pairwise (· < ·)
  | 0, r => mergeG_sorted r List.Pairwise.nil
  | d + 1, r => by
      simp only [normG]
      split_ifs
      · exact mergeG_sorted r List.Pairwise.nil
      · exact mergeG_sorted _ (normG_sorted d _)

theorem nzG_sorted : ∀ {l : Row}, (l.map Prod.fst).Pairwise (· < ·) → ((nzG l).map Prod.fst).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | e :: rest, hl => by
      have ih := @nzG_sorted rest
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

theorem nrmR_sorted (r : Row) : ((nrmR r).map Prod.fst).Pairwise (· < ·) :=
  nzG_sorted (normG_sorted 14 r)

theorem admW_of_sorted : ∀ (l : List ℚ) (r : Row) (i : ℕ),
    (r.map Prod.fst).Pairwise (· < ·) →
    (∀ e ∈ r, i ≤ e.1 ∧ e.1 < i + l.length) →
    admW r i l = true
  | [], [], _, _, _ => rfl
  | [], (c, v) :: _, i, _, h => by
      have := h (c, v) (List.mem_cons_self ..)
      simp at this; omega
  | _ :: ls, [], _, _, _ => rfl
  | x :: ls, (c, v) :: rest, i, hs, hb => by
      simp only [List.map_cons, List.pairwise_cons] at hs
      have hc := hb (c, v) (List.mem_cons_self ..)
      simp only [List.length_cons] at hc
      simp only [admW]
      by_cases hci : c = i
      · subst hci; rw [if_pos rfl]
        apply admW_of_sorted ls rest (c + 1) hs.2
        intro e he
        have h1 : c < e.1 := hs.1 e.1 (List.mem_map_of_mem he)
        have h2 := hb e (List.mem_cons_of_mem _ he)
        simp only [List.length_cons] at h2
        omega
      · rw [if_neg hci]
        have hlt : i < c := by omega
        rw [if_pos hlt]
        apply admW_of_sorted ls ((c, v) :: rest) (i + 1) (List.pairwise_cons.mpr hs)
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · omega
        · have h1 : c < e.1 := hs.1 e.1 (List.mem_map_of_mem hmem)
          have h2 := hb e (List.mem_cons_of_mem _ hmem)
          simp only [List.length_cons] at h2
          omega

theorem idxOf_lt_idxOf : ∀ {cols : List ℕ}, cols.Pairwise (· < ·) →
    ∀ {a b : ℕ}, a ∈ cols → b ∈ cols → a < b → cols.idxOf a < cols.idxOf b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: cs, hcs, a, b, ha, hb, hab => by
      rw [List.pairwise_cons] at hcs
      by_cases hac : a = c
      · subst hac
        have hbc : a ≠ b := by omega
        have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left (Ne.symm hbc)
        rw [List.idxOf_cons_self, List.idxOf_cons_ne cs hbc]
        exact Nat.zero_lt_succ _
      · have ha' : a ∈ cs := (List.mem_cons.mp ha).resolve_left hac
        by_cases hbc : b = c
        · subst hbc
          exfalso; have := hcs.1 a ha'; omega
        · have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left hbc
          rw [List.idxOf_cons_ne _ (Ne.symm hac), List.idxOf_cons_ne _ (Ne.symm hbc)]
          exact Nat.succ_lt_succ (idxOf_lt_idxOf hcs.2 ha' hb' hab)

theorem mem_nrmR_fst {r : Row} {e : ℕ × ℚ} (he : e ∈ nrmR r) : e.1 ∈ r.map Prod.fst := by
  have h1 : e ∈ normG ltN 14 r := List.mem_of_mem_filter he
  have h2 : ∀ (d : ℕ) (s : Row) (x : ℕ × ℚ), x ∈ normG ltN d s → x.1 ∈ s.map Prod.fst :=
    fun d s x hx => (mem_normG_fst ltN d s x.1).mp (List.mem_map_of_mem hx)
  exact h2 14 r e h1

theorem chordRow_cols_lt {sc : Scheme} (_hsc : SC3 sc) {g a : ℕ} (hg : g < 5) (ha : a ≤ sc.A)
    {e : ℕ × ℚ} (he : e ∈ sc.chordRow g a) : e.1 < 1 + 5 * sc.BLK := by
  have hBLK : sc.A < sc.BLK := by unfold Scheme.BLK; omega
  have hcol : sc.colT g a < 1 + 5 * sc.BLK := by
    unfold Scheme.colT
    have : g * sc.BLK + sc.BLK ≤ 5 * sc.BLK := by
      have : g + 1 ≤ 5 := by omega
      nlinarith
    omega
  unfold Scheme.chordRow at he
  split_ifs at he
  · have hm := mem_nrmR_fst he
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h0 | h1
    · omega
    · rw [h1]; unfold Scheme.colT
      have : g * sc.BLK + sc.BLK ≤ 5 * sc.BLK := by nlinarith
      omega
  · simp only [List.mem_singleton] at he; subst he; exact hcol

theorem unimomRow_cols_lt {sc : Scheme} (hsc : SC3 sc) {g t : ℕ} (hg : g < 5) (ht : t ≤ sc.maxd)
    {e : ℕ × ℚ} (he : e ∈ sc.unimomRow g t) : e.1 < 1 + 5 * sc.BLK := by
  unfold Scheme.unimomRow at he
  split_ifs at he
  · simp only [List.mem_singleton] at he; subst he; omega
  · have hm := mem_nrmR_fst he
    simp only [rlin, rsc, List.mem_map, List.mem_flatMap] at hm
    obtain ⟨_, ⟨⟨w, row⟩, ⟨⟨a, qa⟩, hmem1, hwr⟩, ⟨e0, he0, he0eq⟩⟩, heeq⟩ := hm
    injection hwr with _ hrow_eq
    subst hrow_eq
    have hkeys := hsc.keys g hg t ht
    rw [List.all_eq_true] at hkeys
    have ha : a ≤ sc.A := of_decide_eq_true (hkeys (a, qa) hmem1)
    have hlt := chordRow_cols_lt hsc hg ha he0
    have he1 : e.1 = e0.1 := by
      have : (e0.1, w * e0.2).1 = e.1 := by rw [he0eq, heeq]
      exact this.symm
    omega

theorem scMom_cols_lt {sc : Scheme} (hsc : SC3 sc) {st : ℕ} {k : K3}
    (hsupp : sc.supp st k = true) {e : ℕ × ℚ} (he : e ∈ sc.mom st k) : e.1 < 1 + 5 * sc.BLK := by
  unfold Scheme.supp at hsupp
  unfold Scheme.mom at he
  rw [hsc.ng] at hsupp he
  by_cases h2ng : 2 * 5 ≤ st
  · rw [if_pos h2ng] at hsupp; simp at hsupp
  · rw [if_neg h2ng] at hsupp
    by_cases hng : 5 ≤ st
    · rw [if_pos hng] at hsupp he
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsupp
      exact chordRow_cols_lt hsc (by omega) hsupp.2 he
    · rw [if_neg hng] at hsupp he
      by_cases hisG : sc.isG.getD st false = true
      · rw [if_pos hisG] at hsupp he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsupp
        exact unimomRow_cols_lt hsc (by omega) hsupp.2 he
      · rw [if_neg hisG] at hsupp he
        by_cases hk12 : k.1 + k.2.1 = 0
        · rw [if_pos hk12] at hsupp he; rw [decide_eq_true_eq] at hsupp
          exact unimomRow_cols_lt hsc (by omega) hsupp he
        · rw [if_neg hk12] at hsupp he
          by_cases hk23 : k.2.1 + k.2.2 = 0
          · rw [if_pos hk23] at hsupp he; rw [decide_eq_true_eq] at hsupp
            have hpa : sc.pa.getD st 0 < 5 := by
              rw [hsc.pa]; unfold paL3
              have : st < 5 := by omega
              interval_cases st <;> decide
            exact unimomRow_cols_lt hsc hpa hsupp he
          · rw [if_neg hk23] at hsupp he
            by_cases hk13 : k.1 + k.2.2 = 0
            · rw [if_pos hk13] at hsupp he; rw [decide_eq_true_eq] at hsupp
              have hpb : sc.pb.getD st 0 < 5 := by
                rw [hsc.pb]; unfold pbL3
                have : st < 5 := by omega
                interval_cases st <;> decide
              exact unimomRow_cols_lt hsc hpb hsupp he
            · rw [if_neg hk13] at hsupp he
              simp only [List.mem_singleton] at he; subst he
              simp only [decide_eq_true_eq] at hsupp
              have hD : sc.D = 2 * sc.h + 1 := hsc.D
              have hk : k.1 < sc.D ∧ k.2.1 < sc.D ∧ k.2.2 < sc.D := by omega
              set k' := if sc.sy.getD st false && decide (k.2.1 < k.1) then (k.2.1, k.1, k.2.2) else k
              have hk' : k'.1 < sc.D ∧ k'.2.1 < sc.D ∧ k'.2.2 < sc.D := by
                by_cases hsy : (sc.sy.getD st false && decide (k.2.1 < k.1)) = true
                · have hk'_eq : k' = (k.2.1, k.1, k.2.2) := if_pos hsy
                  rw [hk'_eq]; exact ⟨hk.2.1, hk.1, hk.2.2⟩
                · have hk'_eq : k' = k := if_neg hsy
                  rw [hk'_eq]; exact hk
              have hcubic : k'.1 * sc.D * sc.D + k'.2.1 * sc.D + k'.2.2 < sc.D ^ 3 := by
                have h1 : k'.2.1 * sc.D + k'.2.2 < sc.D * sc.D := by nlinarith
                have h2 : k'.1 * (sc.D * sc.D) + sc.D * sc.D ≤ sc.D * (sc.D * sc.D) := by nlinarith
                calc k'.1 * sc.D * sc.D + k'.2.1 * sc.D + k'.2.2
                    < k'.1 * (sc.D * sc.D) + sc.D * sc.D := by linarith
                  _ ≤ sc.D * (sc.D * sc.D) := h2
                  _ = sc.D ^ 3 := by ring
              have hblk : (sc.A + 1) + (k'.1 * sc.D * sc.D + k'.2.1 * sc.D + k'.2.2) < sc.BLK := by
                unfold Scheme.BLK; omega
              have hst5 : (st + 1) * sc.BLK ≤ 5 * sc.BLK := Nat.mul_le_mul_right sc.BLK (by omega)
              have hsucc : (st + 1) * sc.BLK = st * sc.BLK + sc.BLK := Nat.succ_mul st sc.BLK
              unfold Scheme.colM
              omega

theorem mom3_cols_lt {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) {st : ℕ} {k : K3}
    (hsupp : supp3 sc nt st k = true) {e : ℕ × ℚ} (he : e ∈ mom3 sc nt st k) :
    e.1 < 1 + 5 * sc.BLK + 4 * TBLK nt := by
  unfold supp3 at hsupp
  unfold mom3 at he
  by_cases h14 : 14 ≤ st
  · rw [if_pos h14] at hsupp; simp at hsupp
  · rw [if_neg h14] at hsupp
    by_cases h10 : st < 10
    · rw [if_pos h10] at hsupp he
      by_cases hst2 : (st = 2 && decide (0 < k.2.1)) = true
      · rw [if_pos hst2] at hsupp he
        rw [decide_eq_true_eq] at hsupp
        have hm := mem_nrmR_fst he
        simp only [rlin, rsc, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨_, ⟨t, ht, ⟨e0, he0, he0eq⟩⟩, heeq⟩ := hm
        have he1 : e.1 = e0.1 := by
          have : (e0.1, t.1 * e0.2).1 = e.1 := by rw [he0eq, heeq]
          exact this.symm
        have hhm := hsc.hm
        rcases ht with rfl | rfl
        · have hs1 : sc.supp 2 (k.1 + k.2.1, 0, k.2.2) = true := by
            unfold Scheme.supp; rw [hsc.ng, hsc.isG]
            simp only [show ¬(2 * 5 ≤ 2) by omega, show ¬(5 ≤ 2) by omega, ↓reduceIte]
            have hfalse : ([true, true, false, false, false].getD 2 false) = false := rfl
            rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp [decide_eq_true_eq] <;> omega
          have := scMom_cols_lt hsc hs1 he0; omega
        · have hs2 : sc.supp 2 (Thomson.Sem.dist k.1 k.2.1, 0, k.2.2) = true := by
            have hd := dist_le_add k.1 k.2.1
            unfold Scheme.supp; rw [hsc.ng, hsc.isG]
            simp only [show ¬(2 * 5 ≤ 2) by omega, show ¬(5 ≤ 2) by omega, ↓reduceIte]
            have hfalse : ([true, true, false, false, false].getD 2 false) = false := rfl
            rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp [decide_eq_true_eq] <;> omega
          have := scMom_cols_lt hsc hs2 he0; omega
      · rw [if_neg hst2] at hsupp he
        have := scMom_cols_lt hsc hsupp he; omega
    · rw [if_neg h10] at hsupp he
      dsimp only at hsupp he
      by_cases ha : k.1 + k.2.1 + k.2.2 = 0
      · rw [if_pos ha] at he; simp only [List.mem_singleton] at he; subst he; omega
      · rw [if_neg ha] at hsupp he
        by_cases hb : k.2.1 + k.2.2 = 0
        · rw [if_pos hb] at hsupp he; rw [decide_eq_true_eq] at hsupp
          have := unimomRow_cols_lt hsc (edgeG_lt5 (st - 10) 0) hsupp he; omega
        · rw [if_neg hb] at hsupp he
          by_cases hc : k.1 + k.2.2 = 0
          · rw [if_pos hc] at hsupp he; rw [decide_eq_true_eq] at hsupp
            have := unimomRow_cols_lt hsc (edgeG_lt5 (st - 10) 1) hsupp he; omega
          · rw [if_neg hc] at hsupp he
            by_cases hd : k.1 + k.2.1 = 0
            · rw [if_pos hd] at hsupp he; rw [decide_eq_true_eq] at hsupp
              have := unimomRow_cols_lt hsc (edgeG_lt5 (st - 10) 2) hsupp he; omega
            · rw [if_neg hd] at hsupp he
              simp only [List.mem_singleton] at he; subst he
              rw [decide_eq_true_eq] at hsupp
              set tg := st - 10
              set ck := canonTr tg k
              have hsum : ck.1 + ck.2.1 + ck.2.2 = k.1 + k.2.1 + k.2.2 := canonTr_sum tg k
              have hck : ck.1 < 2 * nt + 1 ∧ ck.2.1 < 2 * nt + 1 ∧ ck.2.2 < 2 * nt + 1 := by omega
              have hcub : ck.1 * (2 * nt + 1) * (2 * nt + 1) + ck.2.1 * (2 * nt + 1) + ck.2.2 < TBLK nt := by
                unfold TBLK
                have h1 : ck.2.1 * (2 * nt + 1) + ck.2.2 < (2 * nt + 1) * (2 * nt + 1) := by nlinarith
                have h2 : ck.1 * ((2 * nt + 1) * (2 * nt + 1)) + (2 * nt + 1) * (2 * nt + 1) ≤
                    (2 * nt + 1) * ((2 * nt + 1) * (2 * nt + 1)) := by nlinarith
                calc ck.1 * (2 * nt + 1) * (2 * nt + 1) + ck.2.1 * (2 * nt + 1) + ck.2.2
                    < ck.1 * ((2 * nt + 1) * (2 * nt + 1)) + (2 * nt + 1) * (2 * nt + 1) := by linarith
                  _ ≤ (2 * nt + 1) * ((2 * nt + 1) * (2 * nt + 1)) := h2
                  _ = (2 * nt + 1) ^ 3 := by ring
              have htg : (tg + 1) * TBLK nt ≤ 4 * TBLK nt := Nat.mul_le_mul_right (TBLK nt) (by omega)
              have hsucc : (tg + 1) * TBLK nt = tg * TBLK nt + TBLK nt := Nat.succ_mul tg (TBLK nt)
              unfold colTr
              dsimp only
              omega

theorem entryRow_cols_lt {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3) {ps : List Part}
    (hpOK : partsOK (supp3 sc nt) W ps = true) {e : ℕ × ℚ} (he : e ∈ entryRow (mom3 sc nt) W ps) :
    e.1 < 1 + 5 * sc.BLK + 4 * TBLK nt := by
  unfold entryRow at he
  obtain ⟨e0, he0, he0_eq⟩ := List.mem_map.mp (mem_nrmR_fst he)
  simp only [rlin, rsc, List.mem_flatMap, List.mem_map] at he0
  obtain ⟨_, ⟨p, hp, rfl⟩, e1, he1, rfl⟩ := he0
  unfold opR at he1
  simp only [rlin, rsc, List.mem_flatMap, List.mem_map] at he1
  obtain ⟨_, ⟨ek, hek, rfl⟩, em, hem, rfl⟩ := he1
  dsimp only at hem he0_eq
  simp only [partsOK, List.all_eq_true] at hpOK
  rw [← he0_eq]
  exact mom3_cols_lt hsc nt (hpOK p hp ek hek) hem

theorem entryRow_admW {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3) {ps : List Part}
    (hpOK : partsOK (supp3 sc nt) W ps = true) {l : List ℚ}
    (hl : l.length = 1 + 5 * sc.BLK + 4 * TBLK nt) :
    admW (entryRow (mom3 sc nt) W ps) 0 l = true := by
  apply admW_of_sorted l _ 0 (nrmR_sorted _)
  intro e he
  exact ⟨Nat.zero_le _, by rw [Nat.zero_add, hl]; exact entryRow_cols_lt hsc nt W hpOK he⟩

theorem mkPB_adm {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3)
    (n : ℕ) (L : List (List ℤ)) (sp : BSpec)
    (hblk : blkKeysOK (supp3 sc nt) W n sp = true)
    {l : List ℚ} (hl : l.length = 1 + 5 * sc.BLK + 4 * TBLK nt) :
    allAdm (pairs (mkPB (mom3 sc nt) W n L sp)) (mkPB (mom3 sc nt) W n L sp).cols.length = true ∧
    admW (blkRow (mkPB (mom3 sc nt) W n L sp)) 0 l = true := by
  set mom := mom3 sc nt
  set b := mkPB mom W n L sp
  set gRows := (List.range n).map (fun j => (List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j)))
  set rawCols := gRows.flatMap (fun col => col.flatMap (fun r => r.map Prod.fst))
  set cols := (normG ltN 14 (rawCols.map (fun c => (c, (1 : ℚ))))).map Prod.fst
  have hb_cols : b.cols = cols := rfl
  have hcols_sort : cols.Pairwise (· < ·) := normG_sorted 14 _
  have hmem_cols_of_ij : ∀ j < n, ∀ i < j + 1, ∀ e ∈ entryRow mom W (sp.parts i j), e.1 ∈ cols := by
    intro j hj i hi e he
    have hraw : e.1 ∈ rawCols := by
      rw [List.mem_flatMap]
      refine ⟨(List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j)),
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
      rw [List.mem_flatMap]
      exact ⟨entryRow mom W (sp.parts i j), List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
        List.mem_map_of_mem he⟩
    have hnorm : ∀ (d : ℕ) (s : Row) (c : ℕ), c ∈ s.map Prod.fst → c ∈ (normG ltN d s).map Prod.fst :=
      fun d s c hc => (mem_normG_fst ltN d s c).mpr hc
    apply hnorm 14 (rawCols.map (fun c => (c, (1 : ℚ)))) e.1
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact ⟨e.1, hraw, rfl⟩
  have hprow : ∀ j < n, ∀ i < j + 1,
      prow b i j = (entryRow mom W (sp.parts i j)).map (fun e => (cols.idxOf e.1, e.2)) := by
    intro j hj i hi
    unfold prow
    have h1 : b.rows.getD j [] =
        ((List.range (j + 1)).map (fun i => entryRow mom W (sp.parts i j))).map
          (fun r => r.map (fun e => (cols.idxOf e.1, e.2))) := by
      change (gRows.map _).getD j [] = _
      rw [List.getD_eq_getElem _ _ (by simp [gRows]; omega)]
      simp only [gRows, List.getElem_map, List.getElem_range]
      rfl
    rw [h1, List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_⟩
  · unfold allAdm pairs
    rw [List.all_eq_true]
    intro p hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, i, hi, rfl⟩ := hp
    have hb_n : b.n = n := rfl
    rw [hb_n] at hj
    rw [hprow j hj i hi, hb_cols]
    have hrep_len : (List.replicate cols.length (0 : ℚ)).length = cols.length := List.length_replicate ..
    rw [← hrep_len]
    apply admW_adm
    apply admW_of_sorted
    · rw [List.map_map]
      have hsr : ((entryRow mom W (sp.parts i j)).map Prod.fst).Pairwise (· < ·) := nrmR_sorted _
      have hsub : ∀ {xs : List (ℕ × ℚ)},
          (xs.map Prod.fst).Pairwise (· < ·) →
          (∀ e ∈ xs, e.1 ∈ cols) →
          (xs.map (Prod.fst ∘ fun e => (cols.idxOf e.1, e.2))).Pairwise (· < ·) := by
        intro xs
        induction xs with
        | nil => intros; exact List.Pairwise.nil
        | cons x rest ih =>
          intro hpx hmx
          simp only [List.map_cons, List.pairwise_cons] at hpx ⊢
          refine ⟨?_, ih hpx.2 (fun e he => hmx e (List.mem_cons_of_mem _ he))⟩
          intro y hy
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
          exact idxOf_lt_idxOf hcols_sort (hmx x (List.mem_cons_self ..))
            (hmx e (List.mem_cons_of_mem _ he)) (hpx.1 e.1 (List.mem_map_of_mem he))
      exact hsub hsr (hmem_cols_of_ij j hj i hi)
    · intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      rw [hrep_len, Nat.zero_add]
      exact ⟨Nat.zero_le _, List.idxOf_lt_length_of_mem (hmem_cols_of_ij j hj i hi e0 he0)⟩
  · have hlenL : b.cols.length = (blkLoc b).length := by
      unfold blkLoc; rw [foldCo_length, List.length_replicate]
    have hzip_fst_gen : ∀ cs : List ℕ, (cs.zip (cs.map fun _ => (0 : ℚ))).map Prod.fst = cs := by
      intro cs; induction cs with
      | nil => rfl
      | cons c cs' ih => simp only [List.map_cons, List.zip_cons_cons, ih]
    unfold blkRow
    rw [← admCols_eq_admW l b.cols (blkLoc b) 0 hlenL, admCols_eq_admW l b.cols (b.cols.map fun _ => (0 : ℚ)) 0 (by simp)]
    apply admW_of_sorted
    · rw [hzip_fst_gen, hb_cols]; exact hcols_sort
    · intro e he
      have hc_mem : e.1 ∈ cols := by
        rw [← hb_cols, ← hzip_fst_gen b.cols]; exact List.mem_map_of_mem he
      have hnorm : ∀ (d : ℕ) (s : Row) (c : ℕ), c ∈ (normG ltN d s).map Prod.fst → c ∈ s.map Prod.fst :=
        fun d s c hc => (mem_normG_fst ltN d s c).mp hc
      have h1 := hnorm 14 (rawCols.map (fun c => (c, (1 : ℚ)))) e.1 hc_mem
      simp only [List.map_map, List.mem_map, Function.comp_apply] at h1
      obtain ⟨c', hraw, hc_eq⟩ := h1
      subst hc_eq
      simp only [rawCols, gRows, List.mem_flatMap, List.mem_map, List.mem_range] at hraw
      obtain ⟨colL, ⟨j, hj, hcolL⟩, rL, hrL, e0, he0, he0eq⟩ := hraw
      rw [← hcolL, List.mem_map] at hrL
      obtain ⟨i, hi, hrLeq⟩ := hrL
      rw [List.mem_range] at hi
      rw [← hrLeq] at he0
      simp only [blkKeysOK, List.all_eq_true, List.mem_range] at hblk
      have hpOK := keysOK_partsOK (supp3 sc nt) W _ (hblk j hj i hi)
      rw [← he0eq]
      exact ⟨Nat.zero_le _, by rw [Nat.zero_add, hl]; exact entryRow_cols_lt hsc nt W hpOK he0⟩

theorem zipColSum_single (c : ℕ) (v : ℚ) (g : ℕ) :
    ∀ (cols : List ℕ) (idx : ℕ), idx ≤ c → c < idx + cols.length →
    zipColSum (fun k => if c = k then v else 0) cols idx g =
      if cols.getD (c - idx) 0 = g then v else 0
  | [], _, _, h2 => by simp at h2; omega
  | gc :: gcs, idx, h1, h2 => by
      simp only [List.length_cons] at h2
      simp only [zipColSum]
      by_cases hci : c = idx
      · subst hci
        simp only [↓reduceIte, Nat.sub_self, List.getD_cons_zero]
        have hz : ∀ (l : List ℕ) (i : ℕ), c < i →
            zipColSum (fun k => if c = k then v else 0) l i g = 0 := by
          intro l; induction l with
          | nil => intro _ _; rfl
          | cons x xs ih =>
              intro i hi
              have hne : c ≠ i := by omega
              simp [zipColSum, if_neg hne, ih (i + 1) (by omega)]
        rw [hz gcs (c + 1) (by omega), add_zero]
      · rw [if_neg hci, ite_self, zero_add]
        have hsub : c - idx = (c - (idx + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
        exact zipColSum_single c v g gcs (idx + 1) (by omega) (by omega)

theorem zipColSum_add (f1 f2 : ℕ → ℚ) (g : ℕ) :
    ∀ (cols : List ℕ) (idx : ℕ),
    zipColSum (fun k => f1 k + f2 k) cols idx g = zipColSum f1 cols idx g + zipColSum f2 cols idx g
  | [], _ => by simp [zipColSum]
  | gc :: gcs, idx => by
      simp only [zipColSum, zipColSum_add f1 f2 g gcs (idx + 1)]
      split_ifs <;> ring

theorem zipColSum_mul (w : ℚ) (f : ℕ → ℚ) (g : ℕ) :
    ∀ (cols : List ℕ) (idx : ℕ),
    zipColSum (fun k => w * f k) cols idx g = w * zipColSum f cols idx g
  | [], _ => by simp [zipColSum]
  | gc :: gcs, idx => by
      simp only [zipColSum, zipColSum_mul w f g gcs (idx + 1)]
      split_ifs <;> ring

theorem zipColSum_coeffQ_relabel (cols : List ℕ) (g : ℕ) :
    ∀ (r : Row), (∀ e ∈ r, e.1 < cols.length) →
    zipColSum (coeffQ r) cols 0 g = coeffQ (relabel cols r) g
  | [], _ => by
      have hz : ∀ (l : List ℕ) (i : ℕ), zipColSum (coeffQ []) l i g = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ xs ih =>
            intro i
            rw [zipColSum, ih (i + 1)]
            simp [coeffQ]
      rw [hz]; rfl
  | (c, v) :: rest, h => by
      have hc : c < cols.length := h (c, v) (List.mem_cons_self ..)
      have hfn : coeffQ ((c, v) :: rest) = fun k => (if c = k then v else 0) + coeffQ rest k := by
        funext k; rfl
      rw [hfn, zipColSum_add, zipColSum_single c v g cols 0 (Nat.zero_le _) (by omega),
        Nat.sub_zero, zipColSum_coeffQ_relabel cols g rest (fun e he => h e (List.mem_cons_of_mem _ he))]
      rfl

theorem zipColSum_list_sum {α : Type*} (ps : List α) (f : α → ℕ → ℚ) (cols : List ℕ) (idx g : ℕ) :
    zipColSum (fun k => (ps.map fun p => f p k).sum) cols idx g =
      (ps.map fun p => zipColSum (f p) cols idx g).sum := by
  induction ps with
  | nil =>
      have hz : ∀ (l : List ℕ) (i : ℕ), zipColSum (fun _ => (0 : ℚ)) l i g = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ xs ih => intro i; simp [zipColSum, ih (i + 1)]
      simp [hz]
  | cons p ps ih =>
      have hfn : (fun k => ((p :: ps).map fun q => f q k).sum) =
          fun k => f p k + (ps.map fun q => f q k).sum := by funext k; simp
      rw [hfn, zipColSum_add, ih]; simp

theorem coeffQ_blkRow_mkPB {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3)
    (n : ℕ) (L : List (List ℤ)) (sp : BSpec)
    (hblk : blkKeysOK (supp3 sc nt) W n sp = true) (g : ℕ) :
    coeffQ (blkRow (mkPB (mom3 sc nt) W n L sp)) g =
      (((List.range n).flatMap fun j => (List.range (j + 1)).map fun i =>
        zq (mkPB (mom3 sc nt) W n L sp) i j * coeffQ (entryRow (mom3 sc nt) W (sp.parts i j)) g)).sum := by
  set b := mkPB (mom3 sc nt) W n L sp
  have hadm := (mkPB_adm hsc nt W n L sp hblk (l := List.replicate (1 + 5 * sc.BLK + 4 * TBLK nt) 0)
    (List.length_replicate ..)).1
  have hlen : b.cols.length = (blkLoc b).length := by
    unfold blkLoc; rw [foldCo_length, List.length_replicate]
  unfold blkRow
  rw [coeffQ_zip b.cols (blkLoc b) g hlen]
  have hfg : zipColSum (fun k => (blkLoc b).getD k 0) b.cols 0 g =
      zipColSum (fun k => ((pairs b).map fun p => p.1 * coeffQ p.2 k).sum) b.cols 0 g := by
    have h1 := zipColSum_scale 1 (fun _ => 0) (fun _ => 0) -- unused
    clear h1
    have hloc : ∀ k < b.cols.length,
        (blkLoc b).getD k 0 = ((pairs b).map fun p => p.1 * coeffQ p.2 k).sum := by
      intro k hk
      unfold blkLoc
      have hf := foldCo_getD (pairs b) (List.replicate b.cols.length 0)
        (by rw [List.length_replicate]; exact hadm) k (by rw [List.length_replicate]; exact hk)
      have hrep : (List.replicate b.cols.length (0 : ℚ)).getD k 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
      rw [hf, hrep, zero_add]
    have hwalk : ∀ (cs : List ℕ) (idx : ℕ),
        (∀ k < cs.length, (blkLoc b).getD (idx + k) 0 = ((pairs b).map fun p => p.1 * coeffQ p.2 (idx + k)).sum) →
        zipColSum (fun k => (blkLoc b).getD k 0) cs idx g =
          zipColSum (fun k => ((pairs b).map fun p => p.1 * coeffQ p.2 k).sum) cs idx g := by
      intro cs; induction cs with
      | nil => intro _ _; rfl
      | cons c cs ih =>
          intro idx hk
          have h0 := hk 0 (by simp)
          simp only [Nat.add_zero] at h0
          simp only [zipColSum, h0]
          congr 1
          exact ih (idx + 1) (fun k hk' => by
            have := hk (k + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
    exact hwalk b.cols 0 (fun k hk => by simpa using hloc k hk)
  rw [hfg, zipColSum_list_sum]
  have hok := blockOK_of_mkPB (mom3 sc nt) (supp3 sc nt) W n L sp hblk
  simp only [blockOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hok
  unfold pairs
  have hb_n : b.n = n := rfl
  rw [hb_n, List.map_flatMap, sum_flatMap_Q, sum_flatMap_Q]
  apply congrArg List.sum; apply List.map_congr_left
  intro j hj; rw [List.mem_range] at hj
  rw [List.map_map]
  apply congrArg List.sum; apply List.map_congr_left
  intro i hi; rw [List.mem_range] at hi
  simp only [Function.comp_apply, zipColSum_mul]
  have hadm_ij : adm (prow b i j) 0 b.cols.length = true := by
    simp only [allAdm, pairs, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_range] at hadm
    exact hadm (zq b i j, prow b i j) ⟨j, hj, i, hi, rfl⟩
  have hlt_ij : ∀ e ∈ prow b i j, e.1 < b.cols.length := by
    have haux : ∀ (r : Row) (idx len : ℕ), adm r idx len = true → ∀ e ∈ r, e.1 < idx + len := by
      intro r; induction r with
      | nil => intro _ _ _ _ he; simp at he
      | cons hd tl ih =>
          obtain ⟨c, v⟩ := hd
          intro idx len ha e he
          simp only [adm, Bool.and_eq_true, decide_eq_true_eq] at ha
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ha.1.2
          · have := ih (c + 1) (idx + len - (c + 1)) ha.2 e hmem
            omega
    intro e he; simpa using haux (prow b i j) 0 b.cols.length hadm_ij e he
  rw [zipColSum_coeffQ_relabel b.cols g (prow b i j) hlt_ij]
  have hrel : relabel b.cols (prow b i j) = entryRow (mom3 sc nt) W (sp.parts i j) := (hok j hj i hi).2
  rw [hrel]

/-! #### 4.5.6 Block L-Tree, `evalSpecBlksZ`, `checkSpecInt`, and `check_of_checkSpecInt` -/

structure SpecBlk where
  n : ℕ
  L : List (List ℤ)
  sp : BSpec

def mkSpecPBs (mom : ℕ → K3 → Row) (W : List CS3) (sbs : List SpecBlk) : List PB :=
  sbs.map fun sb => mkPB mom W sb.n sb.L sb.sp

def mkSpecNNs (mom : ℕ → K3 → Row) (W : List CS3) (snns : List (ℚ × List Part)) : List (ℚ × Row) :=
  snns.map fun sn => (sn.1, entryRow mom W sn.2)

def strictIntList : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => k acc.reverse
  | z :: zs, acc, k => withStrictInt z fun z' => strictIntList zs (z' :: acc) k

theorem strictIntList_eq {α : Type*} : ∀ (zs acc : List ℤ) (k : List ℤ → α),
    strictIntList zs acc k = k (acc.reverse ++ zs)
  | [], acc, k => by simp [strictIntList]
  | z :: zs, acc, k => by simp [strictIntList, withStrictInt_eq, strictIntList_eq zs (z :: acc) k]

def buildLTree (n : ℕ) : List (List ℤ) → ℕ → ITree (List ℤ) → Option (ITree (List ℤ))
  | [], idx, lt => if idx == n then some lt else none
  | r :: rs, idx, lt =>
      if r.length == n then
        strictIntList r [] fun r' =>
          lt.setStrict idx r' fun lt' =>
            buildLTree n rs (idx + 1) lt'
      else none

theorem buildLTree_sound (n : ℕ) (L0 : List (List ℤ)) :
    ∀ (rs : List (List ℤ)) (idx : ℕ) (lt ltOut : ITree (List ℤ)),
    (∀ i < idx, lt.get i [] = L0.getD i []) →
    (∀ d < rs.length, L0.getD (idx + d) [] = rs.getD d []) →
    buildLTree n rs idx lt = some ltOut →
    idx + rs.length = n ∧ (∀ r ∈ rs, r.length = n) ∧ (∀ i < n, ltOut.get i [] = L0.getD i [])
  | [], idx, lt, ltOut, hinv, _, h => by
      simp only [buildLTree] at h
      split_ifs at h with heq
      simp only [Option.some.injEq] at h; subst h
      have hidx : idx = n := beq_iff_eq.mp heq; subst hidx
      exact ⟨by simp, fun _ hr => by simp at hr, hinv⟩
  | r :: rs, idx, lt, ltOut, hinv, hL, h => by
      simp only [buildLTree] at h
      split_ifs at h with hrlen
      rw [strictIntList_eq, List.reverse_nil, List.nil_append, ITree.setStrict_eq] at h
      have hr0 : L0.getD idx [] = r := by simpa using hL 0 (by simp)
      have hinv' : ∀ i < idx + 1, (lt.set idx r).get i [] = L0.getD i [] := by
        intro i hi; rw [ITree.get_set]
        by_cases hieq : i = idx
        · subst hieq; rw [if_pos rfl, hr0]
        · rw [if_neg hieq]; exact hinv i (by omega)
      have hL' : ∀ d < rs.length, L0.getD (idx + 1 + d) [] = rs.getD d [] := by
        intro d hd; have := hL (d + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using this
      obtain ⟨hlen, hall, hget⟩ := buildLTree_sound n L0 rs (idx + 1) (lt.set idx r) ltOut hinv' hL' h
      refine ⟨by simp; omega, ?_, hget⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact beq_iff_eq.mp hrlen
      · exact hall x hmem

def evalSpecBlkLoopI (sc : Scheme) (nt tmax : ℕ) (S_uni D_row mul_z : ℤ)
    (ch1Tree uniTree : ITree RowZ) (wTree : ITree CS3Z) (swTree : ITree ℤ)
    (lt : ITree (List ℤ)) (sp : BSpec) (j : ℕ) :
    ℕ → ℕ → List RowZ → Option (List RowZ)
  | 0, _, acc => some acc
  | iRem + 1, i, acc =>
      let z_raw := (if i = j then (1 : ℤ) else 2) * dotZ (lt.get i []) (lt.get j []) * (r2_denZ * mul_z)
      withStrictInt z_raw fun z =>
        if z == 0 then
          evalSpecBlkLoopI sc nt tmax S_uni D_row mul_z ch1Tree uniTree wTree swTree lt sp j iRem (i + 1) acc
        else
          match evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree (sp.parts i j) [] with
          | none => none
          | some erZ =>
              evalSpecBlkLoopI sc nt tmax S_uni D_row mul_z ch1Tree uniTree wTree swTree lt sp j
                iRem (i + 1) (scaleRowZ z erZ :: acc)

def evalSpecBlkLoopJ (sc : Scheme) (nt tmax : ℕ) (S_uni D_row mul_z : ℤ)
    (ch1Tree uniTree : ITree RowZ) (wTree : ITree CS3Z) (swTree : ITree ℤ)
    (lt : ITree (List ℤ)) (sp : BSpec) :
    ℕ → ℕ → List RowZ → Option (List RowZ)
  | 0, _, acc => some acc.reverse
  | jRem + 1, j, acc =>
      match evalSpecBlkLoopI sc nt tmax S_uni D_row mul_z ch1Tree uniTree wTree swTree lt sp j (j + 1) 0 acc with
      | none => none
      | some acc' =>
          evalSpecBlkLoopJ sc nt tmax S_uni D_row mul_z ch1Tree uniTree wTree swTree lt sp jRem (j + 1) acc'

def evalSpecBlksZ (sc : Scheme) (nt tmax : ℕ) (S_uni D_w D_row : ℤ)
    (ch1Tree uniTree : ITree RowZ) (wTree : ITree CS3Z) (swTree : ITree ℤ) :
    List SpecBlk → List RowZ → Option (List RowZ)
  | [], acc => some acc.reverse
  | sb :: sbs, acc =>
      match buildLTree sb.n sb.L 0 .leaf with
      | none => none
      | some lt =>
          match evalSpecBlkLoopJ sc nt tmax S_uni D_row (D_w / D_z) ch1Tree uniTree wTree swTree lt sb.sp sb.n 0 [] with
          | none => none
          | some pairsZ =>
              evalSpecBlksZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree sbs (mergeAllZ 20 pairsZ :: acc)

def evalSpecNNsZ (sc : Scheme) (nt tmax : ℕ) (S_uni D_w D_row : ℤ)
    (ch1Tree uniTree : ITree RowZ) (wTree : ITree CS3Z) (swTree : ITree ℤ) :
    List (ℚ × List Part) → List RowZ → Option (List RowZ)
  | [], acc => some acc.reverse
  | (wt, ps) :: rest, acc =>
      if decide (0 ≤ wt) then
        match scaleQ D_w wt, evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree ps [] with
        | some wtZ, some erZ =>
            evalSpecNNsZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree rest (scaleRowZ wtZ erZ :: acc)
        | _, _ => none
      else none

def checkSpecInt (sc : Scheme) (nt : ℕ) (W : List CS3)
    (D_w S_tb S_w S_ch S_uni D_row D_lim : ℤ) (S_W : List ℤ)
    (sbs : List SpecBlk) (snns : List (ℚ × List Part))
    (obj lim : List ℚ) (claim : ℚ) : Bool :=
  let tmax := max sc.maxd (2 * sc.h)
  if decide (0 < D_w) && decide (0 < D_row) && decide (0 < D_lim) && (D_w % D_z == 0) &&
     decide (tmax < 32) && lenEq lim obj && (obj.length == 5 * sc.BLK + 4 * TBLK nt) &&
     (S_W.length == W.length) then
    match buildAllUniGroups sc tmax S_uni S_ch S_w S_tb 5 .leaf .leaf,
          buildWTreeZ W S_W 0 .leaf .leaf with
    | some (ch1Tree, uniTree), some (wTree, swTree) =>
        match evalSpecBlksZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree sbs [],
              evalSpecNNsZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree snns [] with
        | some psdRows, some nnRows =>
            let coZ := mergeAllZ 20 (psdRows ++ nnRows)
            tailOKZ (D_w * D_row) D_lim ⟨[], [], obj, lim, claim⟩ coZ
        | _, _ => false
    | _, _ => false
  else false

theorem buildWTreeZ_none_ge : ∀ (ws : List CS3) (ss : List ℤ) (idx : ℕ) (wt : ITree CS3Z) (st : ITree ℤ)
    (wtOut : ITree CS3Z) (stOut : ITree ℤ),
    (∀ i, idx ≤ i → wt.getOpt i = none) →
    buildWTreeZ ws ss idx wt st = some (wtOut, stOut) →
    ∀ i, idx + ws.length ≤ i → wtOut.getOpt i = none
  | [], _, idx, wt, _, wtOut, _, hnone, h, i, hi => by
      simp only [buildWTreeZ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; exact hnone i (by simpa using hi)
  | _ :: _, [], _, _, _, _, _, _, h, _, _ => by simp [buildWTreeZ] at h
  | p :: ps, s :: ss, idx, wt, st, wtOut, stOut, hnone, h, i, hi => by
      simp only [buildWTreeZ] at h
      split_ifs at h
      cases hsc : scaleCS3 s p with
      | none => simp [hsc] at h
      | some pz =>
      rw [hsc] at h; dsimp only at h; rw [ITree.setStrict_eq, ITree.setStrict_eq] at h
      apply buildWTreeZ_none_ge ps ss (idx + 1) (wt.set idx pz) (st.set idx s) wtOut stOut _ h i
        (by simp only [List.length_cons] at hi; omega)
      intro j hj
      rw [ITree.getOpt_set, if_neg (by omega)]
      exact hnone j (by omega)

theorem evalSpecBlkLoopI_sound {sc : Scheme} {nt tmax : ℕ} {S_uni D_w D_row : ℤ} {W : List CS3}
    (hdiv : D_w % D_z = 0)
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none)
    {n : ℕ} {L : List (List ℤ)} {sp : BSpec} {lt : ITree (List ℤ)}
    (hlt : ∀ k < n, lt.get k [] = L.getD k [])
    {j : ℕ} (hj : j < n) :
    ∀ (iRem i : ℕ) (acc out : List RowZ),
    i + iRem ≤ j + 1 →
    evalSpecBlkLoopI sc nt tmax S_uni D_row (D_w / D_z) ch1Tree uniTree wTree swTree lt sp j iRem i acc = some out →
    ∀ col : ℕ, ((out.map fun r => coeffZ r col).sum : ℚ) =
      ((acc.map fun r => coeffZ r col).sum : ℚ) +
        (((List.range iRem).map fun d =>
          zq (mkPB (mom3 sc nt) W n L sp) (i + d) j *
            coeffQ (entryRow (mom3 sc nt) W (sp.parts (i + d) j)) col).sum) *
          (((D_w * D_row : ℤ)) : ℚ)
  | 0, i, acc, out, _, h, col => by
      simp only [evalSpecBlkLoopI, Option.some.injEq] at h; subst h; simp
  | iRem + 1, i, acc, out, hle, h, col => by
      simp only [evalSpecBlkLoopI, withStrictInt_eq] at h
      set b := mkPB (mom3 sc nt) W n L sp
      set z_val : ℤ := (if i = j then (1 : ℤ) else 2) * dotZ (lt.get i []) (lt.get j []) * (r2_denZ * (D_w / D_z))
      have hi_lt : i < n := by omega
      have hz_eq : z_val = zInt (D_w / D_z) b i j := by
        show (if i = j then (1 : ℤ) else 2) * dotZ (lt.get i []) (lt.get j []) * (r2_denZ * (D_w / D_z)) = _
        unfold zInt Lrow
        have hbL : b.L = L := rfl
        rw [hbL, hlt i hi_lt, hlt j hj]
      have hzQ : (z_val : ℚ) = zq b i j * (D_w : ℚ) := by
        rw [hz_eq]; exact zInt_cast b i j hdiv
      have hrg : ((List.range (iRem + 1)).map fun d =>
          zq b (i + d) j * coeffQ (entryRow (mom3 sc nt) W (sp.parts (i + d) j)) col).sum =
          zq b i j * coeffQ (entryRow (mom3 sc nt) W (sp.parts i j)) col +
            ((List.range iRem).map fun d =>
              zq b (i + 1 + d) j * coeffQ (entryRow (mom3 sc nt) W (sp.parts (i + 1 + d) j)) col).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero, List.map_map]
        congr 1; apply congrArg List.sum; apply List.map_congr_left
        intro d _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 d]
      by_cases hz0 : (z_val == 0) = true
      · rw [if_pos hz0] at h
        have hz0' : zq b i j * (D_w : ℚ) = 0 := by
          rw [← hzQ]; exact_mod_cast beq_iff_eq.mp hz0
        rw [evalSpecBlkLoopI_sound hdiv hch hut hW hW_out hlt hj iRem (i + 1) acc out (by omega) h col, hrg]
        push_cast
        linear_combination -(hz0' * coeffQ (entryRow (mom3 sc nt) W (sp.parts i j)) col * (D_row : ℚ))
      · rw [if_neg hz0] at h
        cases her : evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree (sp.parts i j) [] with
        | none => simp [her] at h
        | some erZ =>
        rw [her] at h; dsimp only at h
        rw [evalSpecBlkLoopI_sound hdiv hch hut hW hW_out hlt hj iRem (i + 1) _ out (by omega) h col, hrg]
        simp only [List.map_cons, List.sum_cons, Int.cast_add, coeffZ_scaleRowZ, Int.cast_mul,
          hzQ, evalEntryRowZ_sound hch hut hW hW_out her col]
        push_cast; ring

theorem evalSpecBlkLoopJ_sound {sc : Scheme} {nt tmax : ℕ} {S_uni D_w D_row : ℤ} {W : List CS3}
    (hdiv : D_w % D_z = 0)
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none)
    {n : ℕ} {L : List (List ℤ)} {sp : BSpec} {lt : ITree (List ℤ)}
    (hlt : ∀ k < n, lt.get k [] = L.getD k []) :
    ∀ (jRem j : ℕ) (acc out : List RowZ),
    j + jRem ≤ n →
    evalSpecBlkLoopJ sc nt tmax S_uni D_row (D_w / D_z) ch1Tree uniTree wTree swTree lt sp jRem j acc = some out →
    ∀ col : ℕ, ((out.map fun r => coeffZ r col).sum : ℚ) =
      ((acc.map fun r => coeffZ r col).sum : ℚ) +
        (((List.range jRem).flatMap fun dj => (List.range (j + dj + 1)).map fun i =>
          zq (mkPB (mom3 sc nt) W n L sp) i (j + dj) *
            coeffQ (entryRow (mom3 sc nt) W (sp.parts i (j + dj))) col).sum) *
          (((D_w * D_row : ℤ)) : ℚ)
  | 0, j, acc, out, _, h, col => by
      simp only [evalSpecBlkLoopJ, Option.some.injEq] at h; subst h; simp
  | jRem + 1, j, acc, out, hle, h, col => by
      simp only [evalSpecBlkLoopJ] at h
      cases hI : evalSpecBlkLoopI sc nt tmax S_uni D_row (D_w / D_z) ch1Tree uniTree wTree swTree lt sp j (j + 1) 0 acc with
      | none => simp [hI] at h
      | some acc' =>
      rw [hI] at h; dsimp only at h
      have hIs := evalSpecBlkLoopI_sound hdiv hch hut hW hW_out hlt (by omega) (j + 1) 0 acc acc' (by omega) hI col
      simp only [Nat.zero_add] at hIs
      rw [evalSpecBlkLoopJ_sound hdiv hch hut hW hW_out hlt jRem (j + 1) acc' out (by omega) h col, hIs]
      conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons, List.sum_append, Nat.add_zero]
      have hfn : ((((List.range jRem).map (· + 1)).flatMap fun dj => (List.range (j + dj + 1)).map fun i =>
          zq (mkPB (mom3 sc nt) W n L sp) i (j + dj) *
            coeffQ (entryRow (mom3 sc nt) W (sp.parts i (j + dj))) col).sum) =
          (((List.range jRem).flatMap fun dj => (List.range (j + 1 + dj + 1)).map fun i =>
          zq (mkPB (mom3 sc nt) W n L sp) i (j + 1 + dj) *
            coeffQ (entryRow (mom3 sc nt) W (sp.parts i (j + 1 + dj))) col).sum) := by
        rw [List.flatMap_map]
        have hg : (fun a => (List.range (j + (a + 1) + 1)).map fun i =>
            zq (mkPB (mom3 sc nt) W n L sp) i (j + (a + 1)) *
              coeffQ (entryRow (mom3 sc nt) W (sp.parts i (j + (a + 1)))) col) =
          (fun dj => (List.range (j + 1 + dj + 1)).map fun i =>
            zq (mkPB (mom3 sc nt) W n L sp) i (j + 1 + dj) *
              coeffQ (entryRow (mom3 sc nt) W (sp.parts i (j + 1 + dj))) col) := by
          funext dj; simp [Nat.add_assoc, Nat.add_comm 1 dj]
        rw [hg]
      rw [hfn]; ring

theorem evalSpecBlksZ_sound {sc : Scheme} (hsc : SC3 sc) {nt tmax : ℕ} {S_uni D_w D_row : ℤ} {W : List CS3}
    (hdiv : D_w % D_z = 0)
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none) :
    ∀ (sbs : List SpecBlk) (acc out : List RowZ),
    (∀ sb ∈ sbs, blkKeysOK (supp3 sc nt) W sb.n sb.sp = true) →
    evalSpecBlksZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree sbs acc = some out →
    (∀ b ∈ mkSpecPBs (mom3 sc nt) W sbs, shapeOK b = true) ∧
    ∀ col : ℕ, ((out.map fun r => coeffZ r col).sum : ℚ) =
      ((acc.map fun r => coeffZ r col).sum : ℚ) +
        (((mkSpecPBs (mom3 sc nt) W sbs).map fun b => coeffQ (blkRow b) col).sum) * (((D_w * D_row : ℤ)) : ℚ)
  | [], acc, out, _, h => by
      simp only [evalSpecBlksZ, Option.some.injEq] at h; subst h
      exact ⟨fun _ hb => by simp [mkSpecPBs] at hb, fun _ => by simp [mkSpecPBs]⟩
  | sb :: sbs, acc, out, hkeys, h => by
      simp only [evalSpecBlksZ] at h
      cases hlt : buildLTree sb.n sb.L 0 .leaf with
      | none => simp [hlt] at h
      | some lt =>
      rw [hlt] at h; dsimp only at h
      cases hJ : evalSpecBlkLoopJ sc nt tmax S_uni D_row (D_w / D_z) ch1Tree uniTree wTree swTree lt sb.sp sb.n 0 [] with
      | none => simp [hJ] at h
      | some pairsZ =>
      rw [hJ] at h; dsimp only at h
      obtain ⟨hLlen, hLrows, hlt_get⟩ := buildLTree_sound sb.n sb.L sb.L 0 .leaf lt
        (fun _ hi => by omega) (fun _ _ => by simp) hlt
      simp only [Nat.zero_add] at hLlen
      have hshape_sb : shapeOK (mkPB (mom3 sc nt) W sb.n sb.L sb.sp) = true := by
        unfold shapeOK
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
        exact ⟨hLrows, hLlen⟩
      obtain ⟨hshapes, hsum⟩ := evalSpecBlksZ_sound hsc hdiv hch hut hW hW_out sbs
        (mergeAllZ 20 pairsZ :: acc) out (fun x hx => hkeys x (List.mem_cons_of_mem _ hx)) h
      refine ⟨?_, ?_⟩
      · intro b hb
        simp only [mkSpecPBs, List.map_cons, List.mem_cons] at hb
        rcases hb with rfl | hmem
        · exact hshape_sb
        · exact hshapes b hmem
      · intro col
        rw [hsum col]
        have hJs := evalSpecBlkLoopJ_sound hdiv hch hut hW hW_out hlt_get sb.n 0 [] pairsZ (by omega) hJ col
        simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at hJs
        have hblk := coeffQ_blkRow_mkPB hsc nt W sb.n sb.L sb.sp (hkeys sb (List.mem_cons_self ..)) col
        simp only [mkSpecPBs, List.map_cons, List.sum_cons, Int.cast_add, coeffZ_mergeAllZ, hJs, hblk]
        ring

theorem evalSpecNNsZ_sound {sc : Scheme} {nt tmax : ℕ} {S_uni D_w D_row : ℤ} {W : List CS3}
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    (hch : ∀ g < 5, ∃ r : RowZ, ch1Tree.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.chordRow g 1) col * (S_uni : ℚ))
    (hut : ∀ g < 5, ∀ t ≤ tmax, ∃ r : RowZ, uniTree.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (sc.unimomRow g t) col * (S_uni : ℚ))
    (hW : ∀ i < W.length, ∃ pz s, wTree.getOpt i = some pz ∧ swTree.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (W.getD i []) * (s : ℚ))
    (hW_out : ∀ i, W.length ≤ i → wTree.getOpt i = none) :
    ∀ (snns : List (ℚ × List Part)) (acc out : List RowZ),
    evalSpecNNsZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree snns acc = some out →
    (∀ p ∈ mkSpecNNs (mom3 sc nt) W snns, (0 : ℚ) ≤ p.1) ∧
    ∀ col : ℕ, ((out.map fun r => coeffZ r col).sum : ℚ) =
      ((acc.map fun r => coeffZ r col).sum : ℚ) +
        (((mkSpecNNs (mom3 sc nt) W snns).map fun p => p.1 * coeffQ p.2 col).sum) * (((D_w * D_row : ℤ)) : ℚ)
  | [], acc, out, h => by
      simp only [evalSpecNNsZ, Option.some.injEq] at h; subst h
      exact ⟨fun _ hp => by simp [mkSpecNNs] at hp, fun _ => by simp [mkSpecNNs]⟩
  | (wt, ps) :: rest, acc, out, h => by
      simp only [evalSpecNNsZ] at h
      split_ifs at h with hwt0
      rw [decide_eq_true_eq] at hwt0
      cases hwZ : scaleQ D_w wt with
      | none => simp [hwZ] at h
      | some wtZ =>
      rw [hwZ] at h
      cases her : evalPartsZAux sc nt tmax S_uni D_row ch1Tree uniTree wTree swTree ps [] with
      | none => simp [her] at h
      | some erZ =>
      rw [her] at h
      dsimp only at h
      obtain ⟨hpos, hsum⟩ := evalSpecNNsZ_sound hch hut hW hW_out rest (scaleRowZ wtZ erZ :: acc) out h
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [mkSpecNNs, List.map_cons, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact hwt0
        · exact hpos p hmem
      · intro col
        rw [hsum col]
        simp only [mkSpecNNs, List.map_cons, List.sum_cons, Int.cast_add, coeffZ_scaleRowZ, Int.cast_mul,
          scaleQ_sound hwZ, evalEntryRowZ_sound hch hut hW hW_out her col]
        push_cast; ring

theorem check_of_checkSpecInt {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3)
    (D_w S_tb S_w S_ch S_uni D_row D_lim : ℤ) (S_W : List ℤ)
    (sbs : List SpecBlk) (snns : List (ℚ × List Part))
    (c : Cert)
    (hc : c = ⟨mkSpecPBs (mom3 sc nt) W sbs, mkSpecNNs (mom3 sc nt) W snns, c.obj, c.lim, c.claim⟩)
    (hblks : allBlkKeysOK (supp3 sc nt) W (sbs.map fun sb => (sb.n, sb.sp)) = true)
    (hnns : allNNKeysOK (supp3 sc nt) W (snns.map Prod.snd) = true)
    (hint : checkSpecInt sc nt W D_w S_tb S_w S_ch S_uni D_row D_lim S_W sbs snns c.obj c.lim c.claim = true) :
    check c = true := by
  unfold checkSpecInt at hint
  dsimp only at hint
  set tmax := max sc.maxd (2 * sc.h)
  split_ifs at hint with hguard
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
  obtain ⟨⟨⟨⟨⟨⟨⟨hDw, hDrow⟩, hDlim⟩, hdiv⟩, htmax⟩, hleneq⟩, hobj_len⟩, hSW_len⟩ := hguard
  have hDtot : 0 < D_w * D_row := mul_pos hDw hDrow
  cases huni : buildAllUniGroups sc tmax S_uni S_ch S_w S_tb 5 .leaf .leaf with
  | none => simp [huni] at hint
  | some prU =>
  obtain ⟨ch1Tree, uniTree⟩ := prU
  rw [huni] at hint
  cases hwT : buildWTreeZ W S_W 0 .leaf .leaf with
  | none => simp [hwT] at hint
  | some prW =>
  obtain ⟨wTree, swTree⟩ := prW
  rw [hwT] at hint
  dsimp only at hint
  obtain ⟨hch_spec, hut_spec⟩ := buildAllUniGroups_sound sc tmax htmax S_uni S_ch S_w S_tb
    5 .leaf .leaf ch1Tree uniTree (by omega) (fun _ hg => by omega) (fun _ hg => by omega) huni
  have hW_spec := buildWTreeZ_sound W W S_W 0 .leaf .leaf wTree swTree
    (fun _ hi => by omega) (fun _ _ => by simp) hwT
  simp only [Nat.zero_add] at hW_spec
  have hW_out := buildWTreeZ_none_ge W S_W 0 .leaf .leaf wTree swTree (fun _ _ => rfl) hwT
  simp only [Nat.zero_add] at hW_out
  cases hB : evalSpecBlksZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree sbs [] with
  | none => simp [hB] at hint
  | some psdRows =>
  rw [hB] at hint
  cases hN : evalSpecNNsZ sc nt tmax S_uni D_w D_row ch1Tree uniTree wTree swTree snns [] with
  | none => simp [hN] at hint
  | some nnRows =>
  rw [hN] at hint
  dsimp only at hint
  have hsb_keys : ∀ sb ∈ sbs, blkKeysOK (supp3 sc nt) W sb.n sb.sp = true := by
    simp only [allBlkKeysOK, List.all_eq_true, List.mem_map] at hblks
    intro sb hsb; exact hblks (sb.n, sb.sp) ⟨sb, hsb, rfl⟩
  have hsnn_keys : ∀ sn ∈ snns, partsOK (supp3 sc nt) W sn.2 = true := by
    simp only [allNNKeysOK, List.all_eq_true, List.mem_map] at hnns
    intro sn hsn; exact keysOK_partsOK _ _ _ (hnns sn.2 ⟨sn, hsn, rfl⟩)
  obtain ⟨hshapes, hB_sum⟩ := evalSpecBlksZ_sound hsc hdiv hch_spec hut_spec hW_spec hW_out sbs [] psdRows hsb_keys hB
  obtain ⟨hnn_pos, hN_sum⟩ := evalSpecNNsZ_sound hch_spec hut_spec hW_spec hW_out snns [] nnRows hN
  have hpsd_eq : c.psd = mkSpecPBs (mom3 sc nt) W sbs := by conv_lhs => rw [hc]
  have hnn_eq : c.nn = mkSpecNNs (mom3 sc nt) W snns := by conv_lhs => rw [hc]
  set m := c.obj.length + 1
  have hm_eq : m = 1 + 5 * sc.BLK + 4 * TBLK nt := by omega
  have hzl_len : (zl c).length = m := by rw [zl_eq, List.length_replicate]
  have hzl_eq : (zl c).length = 1 + 5 * sc.BLK + 4 * TBLK nt := by rw [hzl_len, hm_eq]
  have hpsd_adm : c.psd.all (fun b => allAdm (pairs b) b.cols.length && admW (blkRow b) 0 (zl c)) = true := by
    rw [hpsd_eq, List.all_eq_true]
    intro b hb
    simp only [mkSpecPBs, List.mem_map] at hb
    obtain ⟨sb, hsb, rfl⟩ := hb
    have ha := mkPB_adm hsc nt W sb.n sb.L sb.sp (hsb_keys sb hsb) hzl_eq
    simp [ha.1, ha.2]
  have hnn_adm : c.nn.all (fun p => admW p.2 0 (zl c)) = true := by
    rw [hnn_eq, List.all_eq_true]
    intro p hp
    simp only [mkSpecNNs, List.mem_map] at hp
    obtain ⟨sn, hsn, rfl⟩ := hp
    exact entryRow_admW hsc nt W (hsnn_keys sn hsn) hzl_eq
  unfold check
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, hpsd_adm⟩, hnn_adm⟩, hleneq⟩, ?_⟩
  · rw [hpsd_eq, List.all_eq_true]; exact hshapes
  · rw [hnn_eq, List.all_eq_true]; intro p hp; exact decide_eq_true (hnn_pos p hp)
  · set coZ := mergeAllZ 20 (psdRows ++ nnRows)
    have hpsd_adm_mem : ∀ b ∈ c.psd,
        allAdm (pairs b) b.cols.length = true ∧ admW (blkRow b) 0 (zl c) = true := by
      have hall := hpsd_adm; simp only [List.all_eq_true, Bool.and_eq_true] at hall; exact hall
    have hhadm_blk : ∀ b ∈ c.psd, adm (blkRow b) 0 m = true := by
      intro b hb; have := admW_adm _ _ _ (hpsd_adm_mem b hb).2; rwa [hzl_len] at this
    have hbase_len : (foldCo c.nn (zl c)).length = m := by rw [foldCo_length, hzl_len]
    obtain ⟨hco_len, hco_get⟩ := coL_length_getD m c.psd (foldCo c.nn (zl c)) hbase_len hhadm_blk
    have hcoZ_spec : ∀ g < m, ((coeffZ coZ g : ℤ) : ℚ) = (coOf c).getD g 0 * ((D_w * D_row : ℤ) : ℚ) := by
      intro g hg
      have h1 := coeffZ_mergeAllZ 20 (psdRows ++ nnRows) g
      rw [List.map_append, List.sum_append] at h1
      have h2 := hB_sum g
      have h3 := hN_sum g
      simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add, ← hpsd_eq, ← hnn_eq] at h2 h3
      have h4 := foldCo_getD c.nn (zl c) (by
        rw [hzl_len]; unfold allAdm; rw [List.all_eq_true]; intro p hp
        have := admW_adm _ _ _ (List.all_eq_true.mp hnn_adm p hp)
        rwa [hzl_len] at this) g (by rwa [hzl_len])
      have hzl0 : (zl c).getD g 0 = 0 := by
        rw [zl_eq, List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; exact hg), List.getElem_replicate]
      rw [hzl0, zero_add] at h4
      unfold coOf
      rw [hco_get g hg, h4]
      calc ((coeffZ coZ g : ℤ) : ℚ)
          = ((psdRows.map fun r => coeffZ r g).sum : ℚ) +
              ((nnRows.map fun r => coeffZ r g).sum : ℚ) := by exact_mod_cast h1
        _ = ((c.nn.map fun p => p.1 * coeffQ p.2 g).sum +
              (c.psd.map fun b => coeffQ (blkRow b) g).sum) * ((D_w * D_row : ℤ) : ℚ) := by
              rw [h2, h3]; ring
    unfold coOf at hcoZ_spec ⊢
    generalize coL c.psd (foldCo c.nn (zl c)) = co at hco_len hcoZ_spec
    cases co with
    | nil => simp [m] at hco_len
    | cons c0 cs =>
        simp only [List.length_cons, m, add_left_inj] at hco_len
        unfold tailOKZ at hint
        cases hp0 : popAtZ 0 coZ with
        | none => simp [hp0] at hint
        | some pr0 =>
            obtain ⟨c0Z, rz1⟩ := pr0
            rw [hp0] at hint; dsimp only at hint
            cases hcw : costWalkZ (D_w * D_row) D_lim c.obj c.lim 1 rz1 0 with
            | none => simp [hcw] at hint
            | some costZ =>
                rw [hcw] at hint; dsimp only at hint
                simp only [decide_eq_true_eq] at hint
                have hge1 := costWalkZ_ge (D_w * D_row) D_lim c.obj c.lim 1 rz1 0 costZ hcw
                obtain ⟨hc0_eq, hrz1_eq⟩ := popAtZ_spec hp0 hge1
                have hc0Q : (c0Z : ℚ) = c0 * ((D_w * D_row : ℤ) : ℚ) := by
                  rw [hc0_eq]; simpa using hcoZ_spec 0 (by simp [m])
                have hcsQ : ∀ j < c.obj.length,
                    ((coeffZ rz1 (1 + j) : ℤ) : ℚ) = cs.getD j 0 * ((D_w * D_row : ℤ) : ℚ) := by
                  intro j hj
                  rw [hrz1_eq (1 + j) (by omega)]
                  have := hcoZ_spec (j + 1) (by simp [m]; omega)
                  simpa [Nat.add_comm 1 j] using this
                have hcostQ := costWalkZ_sound hDtot c.obj cs c.lim 1 rz1 0 costZ hco_len.symm hcsQ hcw
                simp only [Int.cast_zero, zero_add] at hcostQ
                unfold tailOK; dsimp only
                rw [costC_eq, decide_eq_true_eq]
                have hDL_pos : (0 : ℚ) < (((D_w * D_row) * D_lim : ℤ) : ℚ) := by
                  exact_mod_cast mul_pos hDtot hDlim
                have hden_pos : (0 : ℚ) < ((c.claim.den : ℤ) : ℚ) := by
                  simp only [Int.cast_natCast, Nat.cast_pos]
                  exact Nat.pos_of_ne_zero c.claim.den_nz
                have hineqQ : (c.claim.num : ℚ) * (((D_w * D_row) * D_lim : ℤ) : ℚ) ≤
                    (((-c0Z * D_lim - costZ) : ℤ) : ℚ) * ((c.claim.den : ℤ) : ℚ) := by
                  exact_mod_cast hint
                have hrhs : (((-c0Z * D_lim - costZ) : ℤ) : ℚ) =
                    (-c0 - costL c.obj cs c.lim) * (((D_w * D_row) * D_lim : ℤ) : ℚ) := by
                  push_cast at hcostQ ⊢; rw [hc0Q, hcostQ]; push_cast; ring
                rw [hrhs] at hineqQ
                have hclaim_eq : c.claim = (c.claim.num : ℚ) / ((c.claim.den : ℤ) : ℚ) := by
                  simpa using (Rat.num_div_den c.claim).symm
                rw [hclaim_eq, div_le_iff₀ hden_pos]
                exact le_of_mul_le_mul_right (by linarith) hDL_pos

end Thomson.CapFast
