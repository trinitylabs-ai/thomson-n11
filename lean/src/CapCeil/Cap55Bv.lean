import CapCeil.Cap55Psd

/-! # Empty 55° cap, part 3: the anchored BV blocks are positive semidefinite (Claude, 2026-12-12)

Entry `(a,b)` = `avg_pairs T_a(x̂_x) T_b(x̂_z) R_k(h_x,h_z,t) + avg_sites T_aT_b(x̂)(1-h²)^k / 10`
= `(1/110) Σ_{x,z} T_a(x̂_x) T_b(x̂_z) R_k(h_x, h_z, p_x·p_z)` (the diagonal `x = z` gives `(1-h²)^k`),
a pole Fourier sum, nonnegative by `fourier_pos` at the pole `y`. -/

namespace Thomson.Cap55
open Thomson.Sem Thomson.Star Thomson.StarInst Finset
open Thomson.DualCert (Row rval PSDn ext)

noncomputable def ht (sc : Scheme) (c : PoleCfg) (x : Fin 11) : ℝ := nx sc 0 (dot3 c.y (c.p x))

/-- The full double sum. -/
noncomputable def Gbv (sc : Scheme) (c : PoleCfg) (k a b : ℕ) : ℝ :=
  (∑ x : Fin 11, ∑ z : Fin 11, cheb a (ht sc c x) * cheb b (ht sc c z) *
    (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z)) (dot3 (c.p x) (c.p z)) k).1) / 110

theorem Gbv_symm (sc : Scheme) (c : PoleCfg) (k a b : ℕ) : Gbv sc c k a b = Gbv sc c k b a := by
  unfold Gbv; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro z _
  rw [Thomson.StarInst7.qreal_symm, Thomson.StarInst7.dot3_comm (c.p z) (c.p x)]; ring

theorem ev3_powN' (w : CS3) (x y z W' : ℝ) (hw : ev3 w x y z = W') : ∀ n, ev3 (powN w n) x y z = W' ^ n
  | 0 => by simp [powN, ev3_one]
  | n + 1 => by rw [powN, ev3_mulN, ev3_powN' w x y z W' hw n, hw, pow_succ]

theorem su_val (sc : Scheme) (h : SC55 sc) (t : ℝ) :
    ev3 (uvt sc 0 0 1).su (nx sc 0 t) 0 0 = 1 - t ^ 2 := by
  have hu : ev3 (uvt sc 0 0 1).u (nx sc 0 t) 0 0 = t := ev3_crd3 sc 0 0 (h.pos 0 (by norm_num)).1 _ _ _ _ (by simp)
  simp only [UVT.su, ev3_linN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3_mulN, ev3_one, hu]
  push_cast; ring

theorem bv_entry (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n k wq wd : ℕ) (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] =
      [⟨1, 1, (i, 0, 0), (0, j, 0), wq⟩, ⟨1 / 10, 0, (i, 0, 0), (j, 0, 0), wd⟩])
    (hWq : W.getD wq [] = (uvt sc 0 0 1).q k) (hWd : W.getD wd [] = powN (uvt sc 0 0 1).su k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    rval (rowAt rows i j) (fun r => ext (yv sc c) (cols.getD r 0)) = Gbv sc c k i j := by
  rw [blockOK_entry (Sx c) Ox (Cx sc c) sc.mom sc.supp _ (momsem55 sc h c hy.good) W cols rows n _ hok hij hj]
  simp only [BSpec.parts, hP j hj i hij, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, partVal]
  simp only [Sx, Ox, Cx, if_pos (show (1 : ℕ) < 2 by norm_num), if_pos (show (0 : ℕ) < 2 by norm_num),
    show (if (1 : ℕ) < 2 then (1 : ℕ) else 1 - 2) = 1 from rfl, show (if (0 : ℕ) < 2 then (0 : ℕ) else 0 - 2) = 0 from rfl,
    crdG, if_neg (show ¬ (1 : ℕ) < 1 by norm_num), if_pos (show (0 : ℕ) < 1 by norm_num), hWq, hWd]
  have hS1 : c.samp 1 = c.sP := rfl
  have hS0 : c.samp 0 = c.sA := rfl
  rw [hS1, hS0, PoleCfg.avg_sP, PoleCfg.avg_sA]
  -- evaluate the weights
  have eq1 : ∀ x z : Fin 11, ev3 ((uvt sc 0 0 1).q k) (ht sc c x) (ht sc c z) (nx sc 1 (dot3 (c.p x) (c.p z))) =
      (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z)) (dot3 (c.p x) (c.p z)) k).1 := by
    intro x z
    obtain ⟨hu, hv, ht'⟩ := uvt_val sc h c x z
    exact (ev3_qpair (uvt sc 0 0 1) _ _ _ _ _ _ hu hv ht' k).1
  have eq0 : ∀ x : Fin 11, ev3 (powN (uvt sc 0 0 1).su k) (ht sc c x) 0 0 = (1 - dot3 c.y (c.p x) ^ 2) ^ k := by
    intro x; exact ev3_powN' _ _ _ _ _ (su_val sc h _) k
  simp only [m3, cheb_zero, mul_one, one_mul]
  unfold Gbv
  simp only [ht] at eq1 eq0 ⊢
  simp only [eq1, eq0]
  -- split the double sum into off-diagonal and diagonal parts
  have hdiag : ∀ x : Fin 11, (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p x)) (dot3 (c.p x) (c.p x)) k).1 =
      (1 - dot3 c.y (c.p x) ^ 2) ^ k := by
    intro x; rw [hy.unitP x]; exact (Thomson.StarInst7.qreal_diag _ k).1
  have split : ∀ x : Fin 11, ∑ z : Fin 11, cheb i (nx sc 0 (dot3 c.y (c.p x))) * cheb j (nx sc 0 (dot3 c.y (c.p z))) *
      (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z)) (dot3 (c.p x) (c.p z)) k).1 =
      (∑ z : Fin 11, if z ≠ x then (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z)) (dot3 (c.p x) (c.p z)) k).1 *
        cheb i (nx sc 0 (dot3 c.y (c.p x))) * cheb j (nx sc 0 (dot3 c.y (c.p z))) else 0) +
      (1 - dot3 c.y (c.p x) ^ 2) ^ k * cheb i (nx sc 0 (dot3 c.y (c.p x))) * cheb j (nx sc 0 (dot3 c.y (c.p x))) := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    rw [if_neg (not_not.mpr rfl), zero_add, hdiag x]
    have : ∀ z ∈ (univ : Finset (Fin 11)).erase x, (if z ≠ x then (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z))
        (dot3 (c.p x) (c.p z)) k).1 * cheb i (nx sc 0 (dot3 c.y (c.p x))) * cheb j (nx sc 0 (dot3 c.y (c.p z))) else 0) =
        cheb i (nx sc 0 (dot3 c.y (c.p x))) * cheb j (nx sc 0 (dot3 c.y (c.p z))) *
          (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z)) (dot3 (c.p x) (c.p z)) k).1 := by
      intro z hz; rw [if_pos (Finset.mem_erase.mp hz).1]; ring
    rw [Finset.sum_congr rfl this]; ring
  simp only [split, Finset.sum_add_distrib]
  push_cast; ring

theorem bv_psd (sc : Scheme) (h : SC55 sc) (c : PoleCfg) (hy : Hyp sc c) (W : List CS3) (cols : List ℕ)
    (rows : List (List Row)) (n k wq wd : ℕ) (P : List (List (List Part)))
    (hok : blockOK sc.mom sc.supp W cols rows n (.gen P) = true)
    (hP : ∀ j < n, ∀ i ≤ j, (P.getD j []).getD i [] =
      [⟨1, 1, (i, 0, 0), (0, j, 0), wq⟩, ⟨1 / 10, 0, (i, 0, 0), (j, 0, 0), wd⟩])
    (hWq : W.getD wq [] = (uvt sc 0 0 1).q k) (hWd : W.getD wd [] = powN (uvt sc 0 0 1).su k) :
    PSDn (matOf rows cols (ext (yv sc c))) n := by
  intro v
  have hM : ∀ a ∈ range n, ∀ b ∈ range n, matOf rows cols (ext (yv sc c)) a b = Gbv sc c k a b := by
    intro a ha b hb
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    unfold matOf
    split_ifs with hab
    · exact bv_entry sc h c hy W cols rows n k wq wd P hok hP hWq hWd hab hb'
    · rw [bv_entry sc h c hy W cols rows n k wq wd P hok hP hWq hWd (by omega) ha', Gbv_symm]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => by rw [hM a ha b hb]))]
  set ψ : Fin 11 → ℝ := fun x => ∑ a ∈ range n, v a * cheb a (ht sc c x)
  have hf := Thomson.CapHigh.fourier_pos c.y hy.unitY c.p hy.unitP ψ k
  set R : Fin 11 → Fin 11 → ℝ := fun x z => (qreal (dot3 c.y (c.p x)) (dot3 c.y (c.p z)) (dot3 (c.p x) (c.p z)) k).1
  set T : ℕ → Fin 11 → ℝ := fun a x => cheb a (ht sc c x)
  have e : ∑ a ∈ range n, ∑ b ∈ range n, v a * Gbv sc c k a b * v b =
      (∑ x : Fin 11, ∑ z : Fin 11, ψ x * ψ z * R x z) / 110 := by
    have s1 : ∀ a b, v a * Gbv sc c k a b * v b = ∑ x : Fin 11, ∑ z : Fin 11, v a * T a x * (v b * T b z) * R x z / 110 := by
      intro a b; unfold Gbv
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z _
      simp only [T, R]; ring
    simp_rw [s1]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    simp only [ψ]
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul, Finset.sum_div]
  rw [e]
  have : 0 ≤ ∑ x : Fin 11, ∑ z : Fin 11, ψ x * ψ z * R x z := hf
  positivity

end Thomson.Cap55
