import CapCeil.CapW05Pack
set_option Elab.async true

-- FoldBasic
namespace Thomson.CapFast.Fold
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- Check each omitted suffix. Dense inputs use the full row.
def shortRow (r : List ℤ) (n : ℕ) :=
  if (r.drop n).all (· == 0) then r.take n else r

theorem dot_zero (r t : List ℤ) (h : r.all (· == 0) = true) :
    dotZ r t = 0 := by
  rw [dotZ_eq]
  induction r generalizing t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | nil => simp
    | cons y ys => simp [h.1, ih ys h.2]

theorem dot_take (r t : List ℤ) (n : ℕ) (h : (r.drop n).all (· == 0) = true) :
    dotZ (r.take n) t = dotZ r t := by
  induction n generalizing r t with
  | zero => rw [dot_zero r t (by simpa using h)]; simp [dotZ_eq]
  | succ m ih =>
    cases r with
    | nil => simp
    | cons x xs =>
      cases t with
      | nil => simp [dotZ_eq]
      | cons y ys =>
        have h' := ih xs ys (by simpa using h)
        rw [dotZ_eq,dotZ_eq] at h' ⊢
        simp [h']

theorem dot_short (r t : List ℤ) (n : ℕ) : dotZ (shortRow r n) t = dotZ r t := by
  unfold shortRow
  split
  · exact dot_take _ _ _ ‹_›
  · rfl

def z (b : SpecBlk) (i j : ℕ) : ℤ :=
  (if i = j then (1:ℤ) else 2) *
    dotZ (shortRow (b.L.getD i []) (i+1)) (b.L.getD j [])

def atom (a : ℤ) (p : Part) : CS3Z :=
  mul3Z [(p.k1, a * p.c.num)] [(p.k2, 1)]

def test (g w : ℕ) (p : Part) : Bool := p.g == g && p.w == w && p.c.den == 1

def funW (W : List CS3) (w : ℕ) (f : K3 → ℚ) (k : K3) : ℚ :=
  lsumQ (fun l => ((pr3Keys k l).map f).sum) (W.getD w [])

theorem atom_ok {p : Part} {g w : ℕ} (a : ℤ) (W : List CS3) (f : K3 → ℚ)
    (h : test g w p = true) :
    lsum3Z (funW W w f) (atom a p) = a * p.c * lsumQ f (partE W p) * 64 := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  have hc : (p.c.num : ℚ) = p.c := by
    have hh := Rat.num_div_den p.c
    simpa [h.2] using hh
  have step := lsumQ_mul3 f (nrm3 (mul3 (mono3 p.k1) (mono3 p.k2))) (W.getD w [])
  change _ = lsumQ (funW W w f) _ at step
  rw [lsumQ_nrm3] at step
  have step2 := lsumQ_mul3 (funW W w f) (mono3 p.k1) (mono3 p.k2)
  simp only [lsumQ,mono3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul] at step2
  rw [atom,lsum3Z_mul3Z,partE,h.1.2,lsumQ_nrm3]
  simp only [lsum3Z,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.cast_mul,Int.cast_one,one_mul,hc]
  change lsumQ (funW W w f) (mul3 (mono3 p.k1) (mono3 p.k2)) * 8 = _ at step2
  rw [← step2, ← step]
  ring

def polys (b : SpecBlk) (ij : ℕ × ℕ) :=
  (b.sp.parts ij.1 ij.2).map (atom (z b ij.1 ij.2))

def safe (b : SpecBlk) (g w : ℕ) (ij : ℕ × ℕ) :=
  (b.sp.parts ij.1 ij.2).all (test g w)

theorem polys_ok {b : SpecBlk} {ij : ℕ × ℕ} {g w : ℕ}
    (W : List CS3) (F : ℕ → K3 → Row) (col : ℕ)
    (h : safe b g w ij = true) :
    ((polys b ij).map (lsum3Z (funW W w (fun k => coeffQ (F g k) col)))).sum =
    (z b ij.1 ij.2 : ℚ) * coeffQ (entryRow F W (b.sp.parts ij.1 ij.2)) col * 64 := by
  simp only [safe,List.all_eq_true] at h
  rw [polys,List.map_map,entryRow,coeffQ_nrmR,coeffQ_rlin,List.map_map,
    ← sum_map_mul_lQ,← sum_map_mul_rQ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hh := h p hp
  have hg : p.g = g := by simp only [test,Bool.and_eq_true,beq_iff_eq] at hh; exact hh.1.1
  dsimp only [Function.comp_apply]
  rw [atom_ok _ W _ (h p hp),hg,coeffQ_eq_lsumQ,lsumQ_opR]
  simp_rw [coeffQ_eq_lsumQ]
  unfold lsumQ
  ring
end Thomson.CapFast.Fold

-- FoldEnv
namespace Thomson.CapFast.Fold
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
open W05Span
set_option maxHeartbeats 2000000

structure Env where
  s : Scheme
  nt : ℕ
  t : ℕ
  W : List CS3
  u : ℤ
  w : ℤ
  d : ℤ
  ch : ITree RowZ
  un : ITree RowZ
  wt : ITree CS3Z
  sw : ITree ℤ

structure OK (e : Env) : Prop where
  sc : SC3 e.s
  dv : e.w % D_z = 0
  hch : ∀ g < 5, ∃ r : RowZ, e.ch.getOpt g = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (e.s.chordRow g 1) col * (e.u : ℚ)
  hut : ∀ g < 5, ∀ t ≤ e.t, ∃ r : RowZ, e.un.getOpt (g * 32 + t) = some r ∧
      ∀ col : ℕ, (coeffZ r col : ℚ) = coeffQ (e.s.unimomRow g t) col * (e.u : ℚ)
  hw : ∀ i < e.W.length, ∃ pz s, e.wt.getOpt i = some pz ∧ e.sw.getOpt i = some s ∧ 0 < s ∧
      ∀ f : K3 → ℚ, lsum3Z f pz = lsumQ f (e.W.getD i []) * (s : ℚ)
  ho : ∀ i, e.W.length ≤ i → e.wt.getOpt i = none

def ticket (e : Env) (xs : List SpecBlk) (rs : List RowZ) : Prop :=
  OK e → (∀ b ∈ xs, blkKeysOK (supp3 e.s e.nt) e.W b.n b.sp = true) →
  (∀ b ∈ mkSpecPBs (mom3 e.s e.nt) e.W xs, shapeOK b = true) ∧
  ∀ col : ℕ, (val rs col : ℚ) =
    (((mkSpecPBs (mom3 e.s e.nt) e.W xs).map fun b => coeffQ (blkRow b) col).sum) *
      (((e.w * e.d : ℤ)) : ℚ)

variable {e : Env} {xs ys : List SpecBlk} {rs ts : List RowZ}

theorem fromOld (h : Aligned (evalSpecBlksZ e.s e.nt e.t e.u e.w e.d e.ch e.un e.wt e.sw xs []) rs) :
    ticket e xs rs := by
  intro he hk
  obtain ⟨raw,hr,hv⟩ := h
  obtain ⟨hs,hc⟩ := evalSpecBlksZ_sound he.sc he.dv he.hch he.hut he.hw he.ho xs [] raw hk hr
  refine ⟨hs,fun j => ?_⟩
  rw [←hv]
  simpa only [val,List.map_nil,List.sum_nil,Int.cast_zero,zero_add] using hc j

theorem combine (h : ticket e xs rs) (k : ticket e ys ts) :
    ticket e (xs ++ ys) (rs ++ ts) := by
  intro he hk
  obtain ⟨hs,hc⟩ := h he (fun b hb => hk b (List.mem_append_left _ hb))
  obtain ⟨ht,hd⟩ := k he (fun b hb => hk b (List.mem_append_right _ hb))
  constructor
  · intro b hb
    simp only [mkSpecPBs,List.map_append,List.mem_append] at hb
    exact hb.elim (hs b) (ht b)
  · intro j
    rw [val_app,Int.cast_add,hc,hd]
    simp only [mkSpecPBs,List.map_append,List.sum_append,add_mul]

theorem compactRows {r : RowZ} (h : ticket e xs rs) (k : mergeAllZ 20 rs = r) :
    ticket e xs [r] := by
  intro he hk
  obtain ⟨ha,hb⟩ := h he hk
  exact ⟨ha,fun j => by rw [← k,val_merge];exact hb j⟩
end Thomson.CapFast.Fold

-- FoldSum
namespace Thomson.CapFast.Fold
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
open W05Span
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

abbrev IJ := ℕ × ℕ
def indices (n : ℕ) : List IJ :=
  (List.range n).flatMap fun j => (List.range (j+1)).map fun i => (i,j)

def partSum (b : SpecBlk) (g w : ℕ) (is : List IJ) : Option CS3Z :=
  if is.all (safe b g w) then some (mergeAll3Z 18 (is.flatMap (polys b))) else none

def form (e : Env) (b : SpecBlk) (col : ℕ) (ij : IJ) : ℚ :=
  zq (mkPB (mom3 e.s e.nt) e.W b.n b.L b.sp) ij.1 ij.2 *
  coeffQ (entryRow (mom3 e.s e.nt) e.W (b.sp.parts ij.1 ij.2)) col

def fac (e : Env) := r2_denZ * (e.w / D_z)

theorem z_ok (e : Env) (b : SpecBlk) (i j : ℕ) (h : OK e) :
    (z b i j : ℚ) * (fac e : ℚ) =
    zq (mkPB (mom3 e.s e.nt) e.W b.n b.L b.sp) i j * (e.w : ℚ) := by
  rw [← zInt_cast _ _ _ h.dv, ← Int.cast_mul]
  unfold z
  rw [dot_short]
  rfl

def repr (b : SpecBlk) (g w : ℕ) (is : List IJ) (a : CS3Z) :=
  ∀ e : Env, OK e → ∀ col : ℕ,
    lsum3Z (funW e.W w (fun k => coeffQ (mom3 e.s e.nt g k) col)) a * (fac e : ℚ) =
    (is.map (form e b col)).sum * (e.w : ℚ) * 64

theorem partSum_ok {b : SpecBlk} {g w : ℕ} {is : List IJ} {a : CS3Z}
    (h : partSum b g w is = some a) : repr b g w is a := by
  unfold partSum at h
  split at h
  · rename_i hs
    injection h with hh
    subst a
    rw [List.all_eq_true] at hs
    intro e he col
    rw [lsum3Z_mergeAll3Z, List.map_flatMap, sum_flatMap_Q,
        ← sum_map_mul_rQ, ← sum_map_mul_rQ, ← sum_map_mul_rQ]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ij hij
    rw [polys_ok e.W (mom3 e.s e.nt) col (hs _ hij), form]
    linear_combination 64 * coeffQ (entryRow (mom3 e.s e.nt) e.W (b.sp.parts ij.1 ij.2)) col *
      z_ok e b ij.1 ij.2 he
  · contradiction

theorem fuse {b : SpecBlk} {g w : ℕ} {i j : List IJ} {a c p : CS3Z}
    (ha : repr b g w i a) (hc : repr b g w j c) (he : merge3Z a c = p) :
    repr b g w (i ++ j) p := by
  intro e h col
  rw [←he, lsum3Z_merge3Z, add_mul,ha e h col,hc e h col,List.map_append,List.sum_append]
  ring

def finishPoly (e : Env) (g w : ℕ) (a : CS3Z) : Option RowZ :=
  match e.wt.getOpt w, e.sw.getOpt w with
  | some wz, some sw =>
    let den := 128 * e.u * sw
    if e.d % den == 0 then
      (evalOp3Z e.s e.nt e.t e.u e.ch e.un g (mul3Z a wz) []).map
        (scaleRowZ (fac e * (e.d / den)))
    else none
  | _,_ => none

theorem finish_ok {e : Env} {b : SpecBlk} {g w : ℕ} {a : CS3Z} {r : RowZ}
    (hshape : b.L.length = b.n ∧ ∀ row ∈ b.L, row.length = b.n)
    (ha : repr b g w (indices b.n) a)
    (h : finishPoly e g w a = some r) :
    ticket e [b] [r] := by
  intro he hk
  constructor
  · intro x hx
    simp only [mkSpecPBs,List.map_cons,List.map_nil,List.mem_singleton] at hx
    subst x
    unfold shapeOK
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨hshape.2,hshape.1⟩
  · intro col
    unfold finishPoly at h
    have hw_lt : w < e.W.length := by
      by_contra! hw
      rw [he.ho w hw] at h
      contradiction
    obtain ⟨wz,sw,hwz,hsw,_,hws⟩ := he.hw w hw_lt
    rw [hwz,hsw] at h
    dsimp only at h
    split at h
    · rename_i hd
      have ht : (128 * e.u * sw) * (e.d / (128 * e.u * sw)) = e.d :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hd))
      obtain ⟨row,hr,rfl⟩ := Option.map_eq_some_iff.mp h
      have ho := evalOp3Z_sound he.hch he.hut g (mul3Z a wz) [] row hr col
      simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_add] at ho
      let f := fun k => coeffQ (mom3 e.s e.nt g k) col
      have hv : lsum3Z f (mul3Z a wz) = lsum3Z (funW e.W w f) a * (sw : ℚ) := by
        rw [lsum3Z_mul3Z]
        unfold lsum3Z
        rw [← sum_map_mul_rQ]
        apply congrArg List.sum; apply List.map_congr_left
        intro v _
        change (v.2 : ℚ) * lsum3Z (fun k => ((pr3Keys v.1 k).map f).sum) wz = _
        rw [hws, ← mul_assoc]
        rfl
      have hb := coeffQ_blkRow_mkPB he.sc e.nt e.W b.n b.L b.sp (hk b (by simp)) col
      have hx := ha e he col
      have hi : ((indices b.n).map (form e b col)).sum =
          coeffQ (blkRow (mkPB (mom3 e.s e.nt) e.W b.n b.L b.sp)) col := by
        rw [hb,indices,List.map_flatMap]
        simp only [List.map_map, Function.comp_def,form]
      rw [hi] at hx
      change (coeffZ row col : ℚ) = lsum3Z f (mul3Z a wz) * _ at ho
      rw [hv] at ho
      simp only [val,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero,
        coeffZ_scaleRowZ,Int.cast_mul,ho,mkSpecPBs]
      change lsum3Z (funW e.W w f) a * (fac e : ℚ) = _ at hx
      generalize hz : coeffQ (blkRow (mkPB (mom3 e.s e.nt) e.W b.n b.L b.sp)) col = zc at *
      generalize hh : lsum3Z (funW e.W w f) a = value at *
      have ht' := congrArg (fun z : ℤ => (z : ℚ)) ht
      dsimp only at ht'
      push_cast at ht' ⊢
      linear_combination 2 * (sw : ℚ) * (e.u : ℚ) *
        ((e.d / (128 * e.u * sw) : ℤ) : ℚ) * hx + zc * (e.w : ℚ) * ht'
    · contradiction
end Thomson.CapFast.Fold

-- FoldFinish
namespace Thomson.CapFast.W05Span
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
-- Same rational checker proof as CapFast.check_of_checkSpecInt.
-- psdRows are allowed to be split across rows with identical coefficient sums.
theorem finishFold {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3)
    (D_w S_tb S_w S_ch S_uni D_row D_lim : ℤ) (S_W : List ℤ)
    (sbs : List SpecBlk) (snns : List (ℚ × List Part))
    (c : Cert)
    (hc : c = ⟨mkSpecPBs (mom3 sc nt) W sbs, mkSpecNNs (mom3 sc nt) W snns, c.obj, c.lim, c.claim⟩)
    (hblks : allBlkKeysOK (supp3 sc nt) W (sbs.map fun sb => (sb.n, sb.sp)) = true)
    (hnns : allNNKeysOK (supp3 sc nt) W (snns.map Prod.snd) = true)
    {ch1Tree uniTree : ITree RowZ} {wTree : ITree CS3Z} {swTree : ITree ℤ}
    {psdRows nnRows : List RowZ}
    (hguard : W05Add.guard sc nt W S_W D_w D_row D_lim c.obj c.lim = true)
    (huni : buildAllUniGroups sc (max sc.maxd (2 * sc.h)) S_uni S_ch S_w S_tb 5 .leaf .leaf = some (ch1Tree,uniTree))
    (hwT : buildWTreeZ W S_W 0 .leaf .leaf = some (wTree,swTree))
    (hsum : Fold.ticket ⟨sc, nt, max sc.maxd (2 * sc.h), W, S_uni, D_w, D_row, ch1Tree, uniTree, wTree, swTree⟩ sbs psdRows)
    (hN : evalSpecNNsZ sc nt (max sc.maxd (2 * sc.h)) S_uni D_w D_row ch1Tree uniTree wTree swTree snns [] = some nnRows)
    (hint : tailOKZ (D_w * D_row) D_lim ⟨[], [], c.obj, c.lim, c.claim⟩ (mergeAllZ 20 (psdRows ++ nnRows)) = true) :
    check c = true := by
  unfold W05Add.guard at hguard
  set tmax := max sc.maxd (2 * sc.h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
  obtain ⟨⟨⟨⟨⟨⟨⟨hDw, hDrow⟩, hDlim⟩, hdiv⟩, htmax⟩, hleneq⟩, hobj_len⟩, hSW_len⟩ := hguard
  have hDtot : 0 < D_w * D_row := mul_pos hDw hDrow
  obtain ⟨hch_spec, hut_spec⟩ := buildAllUniGroups_sound sc tmax htmax S_uni S_ch S_w S_tb
    5 .leaf .leaf ch1Tree uniTree (by omega) (fun _ hg => by omega) (fun _ hg => by omega) huni
  have hW_spec := buildWTreeZ_sound W W S_W 0 .leaf .leaf wTree swTree
    (fun _ hi => by omega) (fun _ _ => by simp) hwT
  simp only [Nat.zero_add] at hW_spec
  have hW_out := buildWTreeZ_none_ge W S_W 0 .leaf .leaf wTree swTree (fun _ _ => rfl) hwT
  simp only [Nat.zero_add] at hW_out
  have hsb_keys : ∀ sb ∈ sbs, blkKeysOK (supp3 sc nt) W sb.n sb.sp = true := by
    simp only [allBlkKeysOK, List.all_eq_true, List.mem_map] at hblks
    intro sb hsb; exact hblks (sb.n, sb.sp) ⟨sb, hsb, rfl⟩
  have hsnn_keys : ∀ sn ∈ snns, partsOK (supp3 sc nt) W sn.2 = true := by
    simp only [allNNKeysOK, List.all_eq_true, List.mem_map] at hnns
    intro sn hsn; exact keysOK_partsOK _ _ _ (hnns sn.2 ⟨sn, hsn, rfl⟩)
  obtain ⟨hshapes, hB_sum⟩ := hsum ⟨hsc,hdiv,hch_spec,hut_spec,hW_spec,hW_out⟩ hsb_keys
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
      dsimp only [Fold.Env.s,Fold.Env.nt,Fold.Env.W,Fold.Env.w,Fold.Env.d,val] at h2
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

end Thomson.CapFast.W05Span
