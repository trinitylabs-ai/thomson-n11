import CapCeil.CapW05Span
namespace Thomson.CapFast.W05Span
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
-- Same rational checker proof as CapFast.check_of_checkSpecInt.
-- psdRows are allowed to be split across rows with identical coefficient sums.
theorem finish {sc : Scheme} (hsc : SC3 sc) (nt : ℕ) (W : List CS3)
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
    (hsum : Aligned (evalSpecBlksZ sc nt (max sc.maxd (2 * sc.h)) S_uni D_w D_row ch1Tree uniTree wTree swTree sbs []) psdRows)
    (hN : evalSpecNNsZ sc nt (max sc.maxd (2 * sc.h)) S_uni D_w D_row ch1Tree uniTree wTree swTree snns [] = some nnRows)
    (hint : tailOKZ (D_w * D_row) D_lim ⟨[], [], c.obj, c.lim, c.claim⟩ (mergeAllZ 20 (psdRows ++ nnRows)) = true) :
    check c = true := by
  obtain ⟨rawRows,hB,equiv⟩ := hsum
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
  obtain ⟨hshapes, hB_sum⟩ := evalSpecBlksZ_sound hsc hdiv hch_spec hut_spec hW_spec hW_out sbs [] rawRows hsb_keys hB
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
      have ee := equiv g
      unfold val at ee
      rw [ee] at h2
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
