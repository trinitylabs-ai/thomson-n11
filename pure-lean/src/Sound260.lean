import Ticket
import FaceMVT

namespace Thomson.Graph18.Fixed
open FaceMVT Real Set
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {X Y Z : I} {x y z : ℝ} {p : Price}
theorem height_ok (p : Price) : p.H.ok p.h := by
  simp only [Price.H,Price.h]
  split
  · have h := frac_ok (a:=5667263^2) (b:=10^14) (by decide)
    norm_num at h ⊢
    exact h
  · have h := frac_ok (a:=6222^2) (b:=10^8) (by decide)
    norm_num [h18] at h ⊢
    exact h

theorem expose (h : p.ok x y z) (a : (if p.rim then 0 ≤ m else m ≤ (0:ℤ)))
    (hc : (p.need:ℝ) ≤ rate p.a p.b p.c p.u p.v p.w p.h m x y z) : p.claim x y z := by
  have hs : (m:ℝ)*shifted p.h x y z ≤ 0 := by
    unfold Price.ok at h
    split at h <;> rename_i hb
    · simp only [if_pos hb] at a
      exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast a) h
    · simp only [if_neg hb] at a
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast a) h
  exact hc.trans (add_le_of_nonpos_right hs)

theorem credit_ok (p : Price) (m i j k : ℤ) :
    atQ (credit p m i j k).a ≤ (p.u:ℝ)*atQ i + (p.v:ℝ)*atQ j + (p.w:ℝ)*atQ k +
      (m:ℝ)*shifted p.h (atQ i) (atQ j) (atQ k) :=
  lower (add_ok (add_ok (add_ok (mul_ok (nt_ok p.u) (pt_ok i))
    (mul_ok (nt_ok p.v) (pt_ok j))) (mul_ok (nt_ok p.w) (pt_ok k)))
    (mul_ok (nt_ok m) (shift_ok (height_ok p) (pt_ok i) (pt_ok j) (pt_ok k))))

theorem debit_ok (a b c u m : ℤ) {h : ℝ} {H : I} (hh : H.ok h)
    (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (hr : ready X Y Z) {x' : ℝ}
    (hx' : X.ok x') (i : ℤ) :
    atQ (debit a b c u m H X Y Z i) ≤ slopeX a b c u h m x y z * (x'-atQ i) :=
  lower (mul_ok (slope_ok a b c u m hh hx hy hz hr) (sub_ok hx' (pt_ok i)))

private theorem num_pay {n a b c d e f g : ℤ} (h : n*Q ≤ a+b+c+d+e+f+g) :
    (n:ℝ) ≤ atQ a+atQ b+atQ c+atQ d+atQ e+atQ f+atQ g := by
  unfold atQ
  simp only [←add_div]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
  rw [←qeq]
  exact_mod_cast h

theorem price_ok (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (hp : p.ok x y z)
    {m i j k : ℤ} {s t r : ℕ} (hv : check p X Y Z m i j k s t r = true) : p.claim x y z := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,hm⟩,rx⟩,ry⟩,rz⟩,hs⟩,ht⟩,hr⟩,ha⟩ := hv
  have hx0 : X.ok (atQ i) := base_ok hi
  have hy0 : Y.ok (atQ j) := base_ok hj
  have hz0 : Z.ok (atQ k) := base_ok hk
  have ha1 := base_lower (a:=p.a) (k:=s) (pt_ok i) (pt_ok j) (pt_ok k) hs
  have ha2 := base_lower (a:=p.b) (k:=t) (pt_ok j) (pt_ok i) (pt_ok k) ht
  have ha3 := base_lower (a:=p.c) (k:=r) (pt_ok k) (pt_ok i) (pt_ok j) hr
  have center := add_le_add (add_le_add (add_le_add ha1 ha2) ha3) (credit_ok p m i j k)
  simp only [←add_assoc] at center
  apply expose hp hm
  refine (num_pay ha).trans ((add_le_add (add_le_add (add_le_add center (le_refl _)) (le_refl _)) (le_refl _)).trans ?_)
  apply price_mvt
  · intro a h
    have sx := segment hx0 hx h
    have sy := segment hy0 hy h
    have sz := segment hz0 hz h
    exact ⟨pos (unit_ok sx) rx.1,pos (unit_ok sy) ry.1,pos (unit_ok sz) rz.1,pos (det_ok sx sy sz) rx.2.1⟩
  · intro a h
    have sx := segment hx0 hx h
    have sy := segment hy0 hy h
    have sz := segment hz0 hz h
    exact ⟨debit_ok _ _ _ _ _ (height_ok p) sx sy sz rx hx i,
      debit_ok _ _ _ _ _ (height_ok p) sy sx sz ry hy j,
      debit_ok _ _ _ _ _ (height_ok p) sz sx sy rz hz k⟩

theorem halves (hx : X.ok x) : (lo X).ok x ∨ (hi X).ok x := by
  rcases le_total (x*2^72) (((X.a+X.b)/2:ℤ):ℝ) with h|h
  · exact .inl ⟨hx.1,h⟩
  · exact .inr ⟨h,hx.2⟩

theorem checked (w : Trace) (hx : X.ok x) (hy : Y.ok y) (hz : Z.ok z) (hp : p.ok x y z)
    (he : ev p X Y Z w = true) : p.claim x y z := by
  induction w generalizing X Y Z with
  | cut =>
    have det' := shift_ok (height_ok p) hx hy hz
    rw [ev] at he
    unfold Price.ok at hp
    split at hp <;> rename_i hr
    · rw [if_pos hr,decide_eq_true_eq] at he
      exact (not_lt_of_ge hp (pos det' he)).elim
    · rw [if_neg hr,decide_eq_true_eq] at he
      have hn : (((shift p.H X Y Z).b:ℤ):ℝ) < 0 := by exact_mod_cast he
      exact (not_lt_of_ge (mul_nonneg hp (by positivity : (0:ℝ) ≤ 2^72)) (det'.2.trans_lt hn)).elim
  | pay => exact price_ok hx hy hz hp (by simpa only [ev] using he)
  | x _ _ ih jh =>
    rw [ev,Bool.and_eq_true] at he
    exact (halves hx).elim (fun h => ih h hy hz he.1) (fun h => jh h hy hz he.2)
  | y _ _ ih jh =>
    rw [ev,Bool.and_eq_true] at he
    exact (halves hy).elim (fun h => ih hx h hz he.1) (fun h => jh hx h hz he.2)
  | z _ _ ih jh =>
    rw [ev,Bool.and_eq_true] at he
    exact (halves hz).elim (fun h => ih hx hy h he.1) (fun h => jh hx hy h he.2)
end Thomson.Graph18.Fixed
#print axioms Thomson.Graph18.Fixed.checked
