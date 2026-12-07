import IntervalJetSoundC

/-!
# Interval jets, soundness part D: sums of terms and literal jets

* `enc_of_jetIn`: a literal jet that contains a sound computed jet is sound.
* `checkTerms_sound`: meaning of `checkTerms`.
* `totalSJ`: the sum of all terms as one function with derivative tensors;
  it is exact along lines, has a symmetric Hessian, and its tensors are
  enclosed entry by entry by `sumV`, `sumG`, `sumH`, `sumT` of the literal jets.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section

theorem mem_within {x : ℝ} {a b : I} (hx : mem x a) (h : a.within b = true) : mem x b := by
  simp only [I.within, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := hx
  have hl : (b.lo : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h.1
  have hu : (a.hi : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast h.2
  exact ⟨le_trans hl h1, le_trans h2 hu⟩

theorem withinList_nth : ∀ (l1 l2 : List I), withinList l1 l2 = true →
    ∀ (a : ℕ) (x : ℝ), mem x (nth I.zero l1 a) → mem x (nth I.zero l2 a)
  | [], [], _, _, _, hx => hx
  | [], _ :: _, h, _, _, _ => by simp [withinList] at h
  | _ :: _, [], h, _, _, _ => by simp [withinList] at h
  | p :: ps, q :: qs, h, a, x, hx => by
      simp only [withinList, Bool.and_eq_true] at h
      cases a with
      | zero => exact mem_within hx h.1
      | succ a => exact withinList_nth ps qs h.2 a x hx

theorem withinMat_nth : ∀ (H1 H2 : List (List I)), withinMat H1 H2 = true →
    ∀ (a b : ℕ) (x : ℝ), mem x (nth I.zero (nth [] H1 a) b) →
      mem x (nth I.zero (nth [] H2 a) b)
  | [], [], _, _, _, _, hx => hx
  | [], _ :: _, h, _, _, _, _ => by simp [withinMat] at h
  | _ :: _, [], h, _, _, _, _ => by simp [withinMat] at h
  | p :: ps, q :: qs, h, a, b, x, hx => by
      simp only [withinMat, Bool.and_eq_true] at h
      cases a with
      | zero => exact withinList_nth p q h.1 b x hx
      | succ a => exact withinMat_nth ps qs h.2 a b x hx

theorem withinTen_nth : ∀ (T1 T2 : List (List (List I))), withinTen T1 T2 = true →
    ∀ (a b c : ℕ) (x : ℝ), mem x (nth I.zero (nth [] (nth [] T1 a) b) c) →
      mem x (nth I.zero (nth [] (nth [] T2 a) b) c)
  | [], [], _, _, _, _, _, hx => hx
  | [], _ :: _, h, _, _, _, _, _ => by simp [withinTen] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [withinTen] at h
  | p :: ps, q :: qs, h, a, b, c, x, hx => by
      simp only [withinTen, Bool.and_eq_true] at h
      cases a with
      | zero => exact withinMat_nth p q h.1 b c x hx
      | succ a => exact withinTen_nth ps qs h.2 a b c x hx

theorem enc_of_jetIn {d3 : Bool} {vs : List ℕ} {J L : Jet} {F : SJ} {z : ℕ → ℝ}
    (hJ : Enc d3 vs J F z) (hin : jetIn J L = true) : Enc d3 vs L F z := by
  simp only [jetIn, Bool.and_eq_true] at hin
  obtain ⟨⟨⟨⟨_, hv⟩, hg⟩, hh⟩, ht⟩ := hin
  exact
    { v := mem_within hJ.v hv
      g := fun a ha => withinList_nth _ _ hg a _ (hJ.g a ha)
      h := fun a b ha hb => withinMat_nth _ _ hh a b _ (hJ.h a b ha hb)
      t := fun hd a b c ha hb hc => withinTen_nth _ _ ht a b c _ (hJ.t hd a b c ha hb hc)
      g0 := hJ.g0
      h0 := hJ.h0
      t0 := hJ.t0 }

/-- What a literal jet list certifies about a term list at the point `z`. -/
def TermsOK (N : ℕ) (ρ z : ℕ → ℝ) (d3 : Bool) (ts : List Term) (Ls : List Jet) : Prop :=
  List.Forall₂ (fun t L => t.e.dom N ρ z ∧ Enc d3 t.vs L (t.e.sj ρ) z) ts Ls

theorem checkTerms_sound {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} {T box : List I}
    (hT : ∀ k i, nthOpt T k = some i → mem (ρ k) i)
    (hbox : ∀ k, k < N → mem (z k) (nth I.zero box k)) :
    ∀ (ts : List Term) (Ls : List Jet), (∀ t, t ∈ ts → ∀ k, k ∈ t.vs → k < N) →
      checkTerms d3 T box ts Ls = true → TermsOK N ρ z d3 ts Ls
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, _, h => by simp [checkTerms] at h
  | _ :: _, [], _, h => by simp [checkTerms] at h
  | t :: ts, L :: Ls, hN, h => by
      simp only [checkTerms, Bool.and_eq_true] at h
      obtain ⟨hin, hrest⟩ := h
      have hok : (evalTerm d3 T box t).ok = true := by
        have h' := hin
        simp only [jetIn, Bool.and_eq_true] at h'
        exact h'.1.1.1.1
      obtain ⟨hd, he⟩ := evalTerm_sound t hT hbox (hN t (by simp)) hok
      exact List.Forall₂.cons ⟨hd, enc_of_jetIn he hin⟩
        (checkTerms_sound hT hbox ts Ls (fun t' ht' => hN t' (List.mem_cons_of_mem _ ht')) hrest)

theorem TermsOK.append {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} :
    ∀ {ts1 ts2 : List Term} {Ls1 Ls2 : List Jet}, TermsOK N ρ z d3 ts1 Ls1 →
      TermsOK N ρ z d3 ts2 Ls2 → TermsOK N ρ z d3 (ts1 ++ ts2) (Ls1 ++ Ls2)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, List.Forall₂.cons h h1, h2 =>
      List.Forall₂.cons h (TermsOK.append h1 h2)

/-! ### The sum of all terms -/

/-- The sum of the terms, with derivative tensors. -/
def totalSJ (ρ : ℕ → ℝ) : List Term → SJ
  | [] => SJ.const 0
  | t :: ts => SJ.add (t.e.sj ρ) (totalSJ ρ ts)

theorem total_symm (ρ z : ℕ → ℝ) : ∀ ts : List Term, (totalSJ ρ ts).Symm z
  | [] => SJ.symm_const 0 z
  | t :: ts => SJ.symm_add (Expr.symm ρ z t.e) (total_symm ρ z ts)

theorem total_exact {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} {ts : List Term} {Ls : List Jet}
    (h : TermsOK N ρ z d3 ts Ls) : (totalSJ ρ ts).Exact N z := by
  induction h with
  | nil => exact SJ.exact_const N 0 z
  | cons hd _ ih => exact SJ.exact_add (Expr.exact N ρ z _ hd.1) ih

theorem total_v {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} {ts : List Term} {Ls : List Jet}
    (h : TermsOK N ρ z d3 ts Ls) : mem ((totalSJ ρ ts).v z) (sumV Ls) := by
  induction h with
  | nil => exact mem_zero
  | cons hd _ ih => exact mem_add hd.2.v ih

theorem total_g {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} {ts : List Term} {Ls : List Jet}
    (h : TermsOK N ρ z d3 ts Ls) (i : ℕ) : mem ((totalSJ ρ ts).g z i) (sumG i ts Ls) := by
  induction h with
  | nil => exact mem_zero
  | @cons t L ts Ls hd _ ih =>
      show mem ((t.e.sj ρ).g z i + (totalSJ ρ ts).g z i) (sumG i (t :: ts) (L :: Ls))
      cases hp : posOf i t.vs with
      | none =>
          have hs : sumG i (t :: ts) (L :: Ls) = sumG i ts Ls := by simp [sumG, hp]
          rw [hs, hd.2.g0 i (posOf_none _ _ hp), zero_add]
          exact ih
      | some a =>
          obtain ⟨ha, hai⟩ := posOf_some _ _ _ hp
          have hs : sumG i (t :: ts) (L :: Ls) = (L.gAt a).add (sumG i ts Ls) := by
            simp [sumG, hp]
          rw [hs]
          have hm := hd.2.g a ha
          rw [hai] at hm
          exact mem_add hm ih

theorem total_h {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} {ts : List Term} {Ls : List Jet}
    (h : TermsOK N ρ z d3 ts Ls) (i j : ℕ) :
    mem ((totalSJ ρ ts).h z i j) (sumH i j ts Ls) := by
  induction h with
  | nil => exact mem_zero
  | @cons t L ts Ls hd _ ih =>
      show mem ((t.e.sj ρ).h z i j + (totalSJ ρ ts).h z i j) (sumH i j (t :: ts) (L :: Ls))
      cases hi : posOf i t.vs with
      | none =>
          have hs : sumH i j (t :: ts) (L :: Ls) = sumH i j ts Ls := by simp [sumH, hi]
          rw [hs, hd.2.h0 i j (Or.inl (posOf_none _ _ hi)), zero_add]
          exact ih
      | some a =>
          cases hj : posOf j t.vs with
          | none =>
              have hs : sumH i j (t :: ts) (L :: Ls) = sumH i j ts Ls := by simp [sumH, hi, hj]
              rw [hs, hd.2.h0 i j (Or.inr (posOf_none _ _ hj)), zero_add]
              exact ih
          | some b =>
              obtain ⟨ha, hai⟩ := posOf_some _ _ _ hi
              obtain ⟨hb, hbj⟩ := posOf_some _ _ _ hj
              have hs : sumH i j (t :: ts) (L :: Ls) = (L.hAt a b).add (sumH i j ts Ls) := by
                simp [sumH, hi, hj]
              rw [hs]
              have hm := hd.2.h a b ha hb
              rw [hai, hbj] at hm
              exact mem_add hm ih

theorem total_t {N : ℕ} {ρ z : ℕ → ℝ} {ts : List Term} {Ls : List Jet}
    (h : TermsOK N ρ z true ts Ls) (i j k : ℕ) :
    mem ((totalSJ ρ ts).t z i j k) (sumT i j k ts Ls) := by
  induction h with
  | nil => exact mem_zero
  | @cons t L ts Ls hd _ ih =>
      show mem ((t.e.sj ρ).t z i j k + (totalSJ ρ ts).t z i j k)
        (sumT i j k (t :: ts) (L :: Ls))
      cases hi : posOf i t.vs with
      | none =>
          have hs : sumT i j k (t :: ts) (L :: Ls) = sumT i j k ts Ls := by simp [sumT, hi]
          rw [hs, hd.2.t0 i j k (Or.inl (posOf_none _ _ hi)), zero_add]
          exact ih
      | some a =>
          cases hj : posOf j t.vs with
          | none =>
              have hs : sumT i j k (t :: ts) (L :: Ls) = sumT i j k ts Ls := by
                simp [sumT, hi, hj]
              rw [hs, hd.2.t0 i j k (Or.inr (Or.inl (posOf_none _ _ hj))), zero_add]
              exact ih
          | some b =>
              cases hk : posOf k t.vs with
              | none =>
                  have hs : sumT i j k (t :: ts) (L :: Ls) = sumT i j k ts Ls := by
                    simp [sumT, hi, hj, hk]
                  rw [hs, hd.2.t0 i j k (Or.inr (Or.inr (posOf_none _ _ hk))), zero_add]
                  exact ih
              | some c =>
                  obtain ⟨ha, hai⟩ := posOf_some _ _ _ hi
                  obtain ⟨hb, hbj⟩ := posOf_some _ _ _ hj
                  obtain ⟨hc, hck⟩ := posOf_some _ _ _ hk
                  have hs : sumT i j k (t :: ts) (L :: Ls)
                      = (L.tAt a b c).add (sumT i j k ts Ls) := by simp [sumT, hi, hj, hk]
                  rw [hs]
                  have hm := hd.2.t rfl a b c ha hb hc
                  rw [hai, hbj, hck] at hm
                  exact mem_add hm ih

/-! ### Reading the assembled tables -/

theorem nth_gradOf {N : ℕ} (ts : List Term) (Ls : List Jet) {i : ℕ} (hi : i < N) :
    nth I.zero (gradOf N ts Ls) i = sumG i ts Ls :=
  nth_tab _ _ _ _ hi

theorem matI_hessOf {N : ℕ} (ts : List Term) (Ls : List Jet) {i j : ℕ} (hi : i < N)
    (hj : j < N) : matI (hessOf N ts Ls) i j = sumH i j ts Ls := by
  simp only [matI, hessOf]
  rw [nth_tab _ _ _ _ hi, nth_tab _ _ _ _ hj]

theorem matI_sliceOf {N : ℕ} (k : ℕ) (ts : List Term) (Ls : List Jet) {i j : ℕ} (hi : i < N)
    (hj : j < N) : matI (sliceOf N k ts Ls) i j = sumT i j k ts Ls := by
  simp only [matI, sliceOf]
  rw [nth_tab _ _ _ _ hi, nth_tab _ _ _ _ hj]

end

end IJet

#print axioms IJet.checkTerms_sound
#print axioms IJet.total_exact
#print axioms IJet.total_t
