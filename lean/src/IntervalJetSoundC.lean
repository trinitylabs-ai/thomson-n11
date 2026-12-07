import IntervalJetSoundA
import IntervalJetSoundB

/-!
# Interval jets, soundness part C: the evaluator encloses the exact derivatives

`Enc d3 vs J F z` says that the jet `J` (computed with active variables `vs`)
encloses the value and derivative tensors of `F` at `z`, and that all
derivatives with respect to non-active variables vanish.  `eval_sound` proves
this for `eval c e` whenever its validity flag is set, together with the
domain condition `e.dom`.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section

/-! ### List helpers -/

theorem nth_irrel {α : Type} (d d' : α) :
    ∀ (l : List α) (a : ℕ), a < l.length → nth d l a = nth d' l a
  | [], a, h => absurd h (Nat.not_lt_zero a)
  | _ :: _, 0, _ => rfl
  | _ :: xs, a + 1, h => nth_irrel d d' xs a (Nat.lt_of_succ_lt_succ h)

theorem posOf_some : ∀ (vs : List ℕ) (i a : ℕ), posOf i vs = some a →
    a < vs.length ∧ nth 0 vs a = i
  | [], i, a, h => by simp [posOf] at h
  | v :: vs, i, a, h => by
      by_cases hv : v = i
      · have hb : (v == i) = true := by simpa using hv
        have h0 : posOf i (v :: vs) = some 0 := by simp [posOf, hb]
        rw [h0] at h
        have ha : 0 = a := Option.some.inj h
        subst ha
        exact ⟨Nat.succ_pos _, hv⟩
      · have hb : (v == i) = false := by simpa using hv
        cases hp : posOf i vs with
        | none => simp [posOf, hb, hp] at h
        | some b =>
            have h1 : posOf i (v :: vs) = some (b + 1) := by simp [posOf, hb, hp]
            rw [h1] at h
            have ha : b + 1 = a := Option.some.inj h
            subst ha
            obtain ⟨h2, h3⟩ := posOf_some vs i b hp
            exact ⟨Nat.succ_lt_succ h2, h3⟩

theorem posOf_none : ∀ (vs : List ℕ) (i : ℕ), posOf i vs = none → i ∉ vs
  | [], _, _ => by simp
  | v :: vs, i, h => by
      by_cases hv : v = i
      · have hb : (v == i) = true := by simpa using hv
        simp [posOf, hb] at h
      · have hb : (v == i) = false := by simpa using hv
        cases hp : posOf i vs with
        | none =>
            have := posOf_none vs i hp
            intro hmem
            rcases List.mem_cons.mp hmem with h1 | h1
            · exact hv h1.symm
            · exact this h1
        | some b => simp [posOf, hb, hp] at h

theorem lookupVar_map (f : ℕ → I) : ∀ (vs : List ℕ) (k : ℕ) (x : I),
    lookupVar k vs (vs.map f) = some x → k ∈ vs ∧ x = f k
  | [], k, x, h => by simp [lookupVar] at h
  | v :: vs, k, x, h => by
      by_cases hv : v = k
      · have hb : (v == k) = true := by simpa using hv
        have h0 : lookupVar k (v :: vs) ((v :: vs).map f) = some (f v) := by
          simp [lookupVar, hb]
        rw [h0] at h
        have hx : f v = x := Option.some.inj h
        exact ⟨by simp [hv], by rw [← hx, hv]⟩
      · have hb : (v == k) = false := by simpa using hv
        have h0 : lookupVar k (v :: vs) ((v :: vs).map f) = lookupVar k vs (vs.map f) := by
          simp [lookupVar, hb]
        rw [h0] at h
        obtain ⟨h1, h2⟩ := lookupVar_map f vs k x h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-! ### Enclosure of derivative tensors by a jet -/

structure Enc (d3 : Bool) (vs : List ℕ) (J : Jet) (F : SJ) (z : ℕ → ℝ) : Prop where
  v : mem (F.v z) J.v
  g : ∀ a, a < vs.length → mem (F.g z (nth 0 vs a)) (J.gAt a)
  h : ∀ a b, a < vs.length → b < vs.length →
    mem (F.h z (nth 0 vs a) (nth 0 vs b)) (J.hAt a b)
  t : d3 = true → ∀ a b c, a < vs.length → b < vs.length → c < vs.length →
    mem (F.t z (nth 0 vs a) (nth 0 vs b) (nth 0 vs c)) (J.tAt a b c)
  g0 : ∀ k, k ∉ vs → F.g z k = 0
  h0 : ∀ k l, (k ∉ vs ∨ l ∉ vs) → F.h z k l = 0
  t0 : ∀ k l p, (k ∉ vs ∨ l ∉ vs ∨ p ∉ vs) → F.t z k l p = 0

theorem enc_const {d3 : Bool} {vs : List ℕ} {c : ℝ} {ci : I} {z : ℕ → ℝ} (hc : mem c ci) :
    Enc d3 vs (jconst vs.length d3 ci) (SJ.const c) z where
  v := hc
  g := fun a ha => by
    simp only [jconst, gAt_mk' ha]
    exact mem_zero
  h := fun a b ha hb => by
    simp only [jconst, hAt_mk' ha hb]
    exact mem_zero
  t := fun hd a b c' ha hb hc' => by
    subst hd
    simp only [jconst, tAt_mk' ha hb hc']
    exact mem_zero
  g0 := fun _ _ => rfl
  h0 := fun _ _ _ => rfl
  t0 := fun _ _ _ _ => rfl

theorem enc_var {d3 : Bool} {vs : List ℕ} {k : ℕ} {x : I} {z : ℕ → ℝ} (hk : k ∈ vs)
    (hx : mem (z k) x) : Enc d3 vs (jvar vs.length d3 vs k x) (SJ.var k) z where
  v := hx
  g := fun a ha => by
    simp only [jvar, gAt_mk' ha]
    show mem (if nth 0 vs a = k then (1 : ℝ) else 0)
      (bif nth k.succ vs a == k then I.one else I.zero)
    rw [nth_irrel k.succ 0 vs a ha]
    by_cases h : nth 0 vs a = k
    · have hb : (nth 0 vs a == k) = true := by simpa using h
      rw [if_pos h, hb]
      exact mem_one
    · have hb : (nth 0 vs a == k) = false := by simpa using h
      rw [if_neg h, hb]
      exact mem_zero
  h := fun a b ha hb => by
    simp only [jvar, hAt_mk' ha hb]
    exact mem_zero
  t := fun hd a b c' ha hb hc' => by
    subst hd
    simp only [jvar, tAt_mk' ha hb hc']
    exact mem_zero
  g0 := fun k' hk' => by
    show (if k' = k then (1 : ℝ) else 0) = 0
    have hne : k' ≠ k := fun h => hk' (h ▸ hk)
    rw [if_neg hne]
  h0 := fun _ _ _ => rfl
  t0 := fun _ _ _ _ => rfl

theorem enc_add {d3 : Bool} {vs : List ℕ} {f g : Jet} {F G : SJ} {z : ℕ → ℝ}
    (hf : Enc d3 vs f F z) (hg : Enc d3 vs g G z) :
    Enc d3 vs (jadd vs.length d3 f g) (SJ.add F G) z where
  v := mem_add hf.v hg.v
  g := fun a ha => by
    simp only [jadd, gAt_mk' ha]
    exact mem_add (hf.g a ha) (hg.g a ha)
  h := fun a b ha hb => by
    simp only [jadd, hAt_mk' ha hb]
    exact mem_add (hf.h a b ha hb) (hg.h a b ha hb)
  t := fun hd a b c ha hb hc => by
    subst hd
    simp only [jadd, tAt_mk' ha hb hc]
    exact mem_add (hf.t rfl a b c ha hb hc) (hg.t rfl a b c ha hb hc)
  g0 := fun k hk => by
    show F.g z k + G.g z k = 0
    rw [hf.g0 k hk, hg.g0 k hk, add_zero]
  h0 := fun k l hkl => by
    show F.h z k l + G.h z k l = 0
    rw [hf.h0 k l hkl, hg.h0 k l hkl, add_zero]
  t0 := fun k l p hklp => by
    show F.t z k l p + G.t z k l p = 0
    rw [hf.t0 k l p hklp, hg.t0 k l p hklp, add_zero]

theorem enc_sub {d3 : Bool} {vs : List ℕ} {f g : Jet} {F G : SJ} {z : ℕ → ℝ}
    (hf : Enc d3 vs f F z) (hg : Enc d3 vs g G z) :
    Enc d3 vs (jsub vs.length d3 f g) (SJ.sub F G) z where
  v := mem_sub hf.v hg.v
  g := fun a ha => by
    simp only [jsub, gAt_mk' ha]
    exact mem_sub (hf.g a ha) (hg.g a ha)
  h := fun a b ha hb => by
    simp only [jsub, hAt_mk' ha hb]
    exact mem_sub (hf.h a b ha hb) (hg.h a b ha hb)
  t := fun hd a b c ha hb hc => by
    subst hd
    simp only [jsub, tAt_mk' ha hb hc]
    exact mem_sub (hf.t rfl a b c ha hb hc) (hg.t rfl a b c ha hb hc)
  g0 := fun k hk => by
    show F.g z k - G.g z k = 0
    rw [hf.g0 k hk, hg.g0 k hk, sub_zero]
  h0 := fun k l hkl => by
    show F.h z k l - G.h z k l = 0
    rw [hf.h0 k l hkl, hg.h0 k l hkl, sub_zero]
  t0 := fun k l p hklp => by
    show F.t z k l p - G.t z k l p = 0
    rw [hf.t0 k l p hklp, hg.t0 k l p hklp, sub_zero]

theorem enc_mul {d3 : Bool} {vs : List ℕ} {f g : Jet} {F G : SJ} {z : ℕ → ℝ}
    (hf : Enc d3 vs f F z) (hg : Enc d3 vs g G z) :
    Enc d3 vs (jmul vs.length d3 f g) (SJ.mul F G) z where
  v := mem_mul hf.v hg.v
  g := fun a ha => by
    simp only [jmul, gAt_mk' ha]
    exact mem_add (mem_mul hf.v (hg.g a ha)) (mem_mul hg.v (hf.g a ha))
  h := fun a b ha hb => by
    simp only [jmul, hAt_mk' ha hb]
    exact mem_add (mem_add (mem_mul hf.v (hg.h a b ha hb)) (mem_mul hg.v (hf.h a b ha hb)))
      (mem_add (mem_mul (hf.g a ha) (hg.g b hb)) (mem_mul (hf.g b hb) (hg.g a ha)))
  t := fun hd a b c ha hb hc => by
    subst hd
    simp only [jmul, tAt_mk' ha hb hc]
    exact mem_add
      (mem_add
        (mem_add (mem_mul hf.v (hg.t rfl a b c ha hb hc)) (mem_mul hg.v (hf.t rfl a b c ha hb hc)))
        (mem_add
          (mem_add (mem_mul (hf.g a ha) (hg.h b c hb hc)) (mem_mul (hf.g b hb) (hg.h a c ha hc)))
          (mem_mul (hf.g c hc) (hg.h a b ha hb))))
      (mem_add
        (mem_add (mem_mul (hg.g a ha) (hf.h b c hb hc)) (mem_mul (hg.g b hb) (hf.h a c ha hc)))
        (mem_mul (hg.g c hc) (hf.h a b ha hb)))
  g0 := fun k hk => by
    show F.v z * G.g z k + G.v z * F.g z k = 0
    rw [hf.g0 k hk, hg.g0 k hk]
    ring
  h0 := fun k l hkl => by
    show (F.v z * G.h z k l + G.v z * F.h z k l) + (F.g z k * G.g z l + F.g z l * G.g z k) = 0
    rw [hf.h0 k l hkl, hg.h0 k l hkl]
    rcases hkl with hk | hl
    · rw [hf.g0 k hk, hg.g0 k hk]
      ring
    · rw [hf.g0 l hl, hg.g0 l hl]
      ring
  t0 := fun k l p hklp => by
    show ((F.v z * G.t z k l p + G.v z * F.t z k l p)
        + ((F.g z k * G.h z l p + F.g z l * G.h z k p) + F.g z p * G.h z k l))
      + ((G.g z k * F.h z l p + G.g z l * F.h z k p) + G.g z p * F.h z k l) = 0
    rw [hf.t0 k l p hklp, hg.t0 k l p hklp]
    rcases hklp with hk | hl | hp
    · rw [hf.g0 k hk, hg.g0 k hk, hf.h0 k p (Or.inl hk), hf.h0 k l (Or.inl hk),
        hg.h0 k p (Or.inl hk), hg.h0 k l (Or.inl hk)]
      ring
    · rw [hf.g0 l hl, hg.g0 l hl, hf.h0 l p (Or.inl hl), hf.h0 k l (Or.inr hl),
        hg.h0 l p (Or.inl hl), hg.h0 k l (Or.inr hl)]
      ring
    · rw [hf.g0 p hp, hg.g0 p hp, hf.h0 l p (Or.inr hp), hf.h0 k p (Or.inr hp),
        hg.h0 l p (Or.inr hp), hg.h0 k p (Or.inr hp)]
      ring

theorem enc_chain {d3 : Bool} {vs : List ℕ} {f : Jet} {F : SJ} {z : ℕ → ℝ}
    {c0 c1 c2 c3 : ℝ → ℝ} {i0 i1 i2 i3 : I} {ok : Bool} (hf : Enc d3 vs f F z)
    (h0 : mem (c0 (F.v z)) i0) (h1 : mem (c1 (F.v z)) i1) (h2 : mem (c2 (F.v z)) i2)
    (h3 : mem (c3 (F.v z)) i3) :
    Enc d3 vs (jchain vs.length d3 f ok i0 i1 i2 i3) (SJ.chain c0 c1 c2 c3 F) z where
  v := h0
  g := fun a ha => by
    simp only [jchain, gAt_mk' ha]
    exact mem_mul h1 (hf.g a ha)
  h := fun a b ha hb => by
    simp only [jchain, hAt_mk' ha hb]
    exact mem_add (mem_mul h1 (hf.h a b ha hb)) (mem_mul h2 (mem_mul (hf.g a ha) (hf.g b hb)))
  t := fun hd a b c ha hb hc => by
    subst hd
    simp only [jchain, tAt_mk' ha hb hc]
    exact mem_add
      (mem_add (mem_mul h1 (hf.t rfl a b c ha hb hc))
        (mem_mul h2
          (mem_add
            (mem_add (mem_mul (hf.g a ha) (hf.h b c hb hc)) (mem_mul (hf.g b hb) (hf.h a c ha hc)))
            (mem_mul (hf.g c hc) (hf.h a b ha hb)))))
      (mem_mul h3 (mem_mul (hf.g a ha) (mem_mul (hf.g b hb) (hf.g c hc))))
  g0 := fun k hk => by
    show c1 (F.v z) * F.g z k = 0
    rw [hf.g0 k hk, mul_zero]
  h0 := fun k l hkl => by
    show c1 (F.v z) * F.h z k l + c2 (F.v z) * (F.g z k * F.g z l) = 0
    rw [hf.h0 k l hkl]
    rcases hkl with hk | hl
    · rw [hf.g0 k hk]
      ring
    · rw [hf.g0 l hl]
      ring
  t0 := fun k l p hklp => by
    show (c1 (F.v z) * F.t z k l p
        + c2 (F.v z) * ((F.g z k * F.h z l p + F.g z l * F.h z k p) + F.g z p * F.h z k l))
      + c3 (F.v z) * (F.g z k * (F.g z l * F.g z p)) = 0
    rw [hf.t0 k l p hklp]
    rcases hklp with hk | hl | hp
    · rw [hf.g0 k hk, hf.h0 k p (Or.inl hk), hf.h0 k l (Or.inl hk)]
      ring
    · rw [hf.g0 l hl, hf.h0 l p (Or.inl hl), hf.h0 k l (Or.inr hl)]
      ring
    · rw [hf.g0 p hp, hf.h0 l p (Or.inr hp), hf.h0 k p (Or.inr hp)]
      ring

/-! ### Soundness of `eval` -/

theorem eval_sound {N : ℕ} {ρ z : ℕ → ℝ} (c : Ctx)
    (hT : ∀ k t, nthOpt c.T k = some t → mem (ρ k) t)
    (hX : ∀ k x, lookupVar k c.vs c.X = some x → k ∈ c.vs ∧ mem (z k) x)
    (hN : ∀ k, k ∈ c.vs → k < N) :
    ∀ e : Expr, (eval c e).ok = true →
      e.dom N ρ z ∧ Enc c.d3 c.vs (eval c e) (e.sj ρ) z
  | .const n, _ => by
      have he : eval c (.const n) = jconst c.vs.length c.d3 (I.pt n) := by simp only [eval]
      rw [he]
      exact ⟨trivial, enc_const (mem_pt n)⟩
  | .atom k, hok => by
      cases h : nthOpt c.T k with
      | none => simp [eval, h, Jet.bad] at hok
      | some t =>
          have he : eval c (.atom k) = jconst c.vs.length c.d3 t := by simp [eval, h]
          rw [he]
          exact ⟨trivial, enc_const (hT k t h)⟩
  | .var k, hok => by
      cases h : lookupVar k c.vs c.X with
      | none => simp [eval, h, Jet.bad] at hok
      | some x =>
          have he : eval c (.var k) = jvar c.vs.length c.d3 c.vs k x := by simp [eval, h]
          rw [he]
          obtain ⟨hk, hx⟩ := hX k x h
          exact ⟨hN k hk, enc_var hk hx⟩
  | .add a b, hok => by
      have he : eval c (.add a b)
          = (jadd c.vs.length c.d3 (eval c a) (eval c b)).settle := by simp only [eval]
      rw [he] at hok ⊢
      rw [settle_eq hok]
      have hok' := settle_ok hok
      simp only [jadd, ok_mk', Bool.and_eq_true] at hok'
      obtain ⟨da, ea⟩ := eval_sound c hT hX hN a hok'.1
      obtain ⟨db, eb⟩ := eval_sound c hT hX hN b hok'.2
      exact ⟨⟨da, db⟩, enc_add ea eb⟩
  | .sub a b, hok => by
      have he : eval c (.sub a b)
          = (jsub c.vs.length c.d3 (eval c a) (eval c b)).settle := by simp only [eval]
      rw [he] at hok ⊢
      rw [settle_eq hok]
      have hok' := settle_ok hok
      simp only [jsub, ok_mk', Bool.and_eq_true] at hok'
      obtain ⟨da, ea⟩ := eval_sound c hT hX hN a hok'.1
      obtain ⟨db, eb⟩ := eval_sound c hT hX hN b hok'.2
      exact ⟨⟨da, db⟩, enc_sub ea eb⟩
  | .mul a b, hok => by
      have he : eval c (.mul a b)
          = (jmul c.vs.length c.d3 (eval c a) (eval c b)).settle := by simp only [eval]
      rw [he] at hok ⊢
      rw [settle_eq hok]
      have hok' := settle_ok hok
      simp only [jmul, ok_mk', Bool.and_eq_true] at hok'
      obtain ⟨da, ea⟩ := eval_sound c hT hX hN a hok'.1
      obtain ⟨db, eb⟩ := eval_sound c hT hX hN b hok'.2
      exact ⟨⟨da, db⟩, enc_mul ea eb⟩
  | .sq a, hok => by
      have he : eval c (.sq a) = (jsq c.vs.length c.d3 (eval c a)).settle := by
        simp only [eval]
      rw [he] at hok ⊢
      rw [settle_eq hok]
      have hok' := settle_ok hok
      simp only [jsq, jmul, ok_mk', Bool.and_eq_true] at hok'
      obtain ⟨da, ea⟩ := eval_sound c hT hX hN a hok'.1
      exact ⟨da, enc_mul ea ea⟩
  | .sqrt a, hok => by
      have he : eval c (.sqrt a) = (jsqrt c.vs.length c.d3 (eval c a)).settle := by
        simp only [eval]
      rw [he] at hok ⊢
      rw [settle_eq hok]
      have hok' := settle_ok hok
      simp only [jsqrt, jchain, ok_mk', Bool.and_eq_true] at hok'
      obtain ⟨da, ea⟩ := eval_sound c hT hX hN a hok'.1
      obtain ⟨hsq, hpos, hlo⟩ := mem_sqrt ea.v hok'.2
      have hw := mem_inv hsq hlo
      exact ⟨⟨da, hpos⟩, enc_chain ea hsq (mem_mul hw mem_half)
        (mem_neg (mem_mul (mem_mul hw (mem_mul hw hw)) mem_quarter))
        (mem_mul (mem_mul (mem_mul hw (mem_mul hw hw)) (mem_mul hw hw)) mem_c38)⟩
  | .inv a, hok => by
      have he : eval c (.inv a) = (jinv c.vs.length c.d3 (eval c a)).settle := by
        simp only [eval]
      rw [he] at hok ⊢
      rw [settle_eq hok]
      have hok' := settle_ok hok
      simp only [jinv, jchain, ok_mk', Bool.and_eq_true, decide_eq_true_eq] at hok'
      obtain ⟨da, ea⟩ := eval_sound c hT hX hN a hok'.1
      have hw := mem_inv ea.v hok'.2
      have hpos := pos_of_mem ea.v hok'.2
      exact ⟨⟨da, hpos⟩, enc_chain ea hw (mem_neg (mem_mul hw hw))
        (mem_mul (mem_mul hw (mem_mul hw hw)) mem_two)
        (mem_neg (mem_mul (mem_mul (mem_mul hw hw) (mem_mul hw hw)) mem_six))⟩

/-- Soundness of the evaluation of one term over a box. -/
theorem evalTerm_sound {N : ℕ} {ρ z : ℕ → ℝ} {d3 : Bool} {T box : List I} (t : Term)
    (hT : ∀ k i, nthOpt T k = some i → mem (ρ k) i)
    (hbox : ∀ k, k < N → mem (z k) (nth I.zero box k))
    (hN : ∀ k, k ∈ t.vs → k < N)
    (hok : (evalTerm d3 T box t).ok = true) :
    t.e.dom N ρ z ∧ Enc d3 t.vs (evalTerm d3 T box t) (t.e.sj ρ) z := by
  have hX : ∀ k x, lookupVar k t.vs (t.vs.map (nth I.zero box)) = some x →
      k ∈ t.vs ∧ mem (z k) x := by
    intro k x h
    obtain ⟨hk, hx⟩ := lookupVar_map (nth I.zero box) t.vs k x h
    rw [hx]
    exact ⟨hk, hbox k (hN k hk)⟩
  exact eval_sound ⟨d3, t.vs, t.vs.map (nth I.zero box), T⟩ hT hX hN t.e hok

end

end IJet

#print axioms IJet.eval_sound
#print axioms IJet.evalTerm_sound
