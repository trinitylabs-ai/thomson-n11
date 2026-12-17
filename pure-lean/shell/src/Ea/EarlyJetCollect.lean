import EarlyJetPoly
namespace Thomson.EarlyJet.Packed
open Finset Packet Four
noncomputable section
set_option maxHeartbeats 900000

theorem collect1 (u : Dir) :
    total (fun e => eq01 (short e) (rounded u e)) = ∑ p, R1 p * u p := by
  have hh (l : List PairRow) :
      fold l (fun e => eq01 (short e) (rounded u e)) =
        ∑ p, (((l.map fun e => lineEntry e p).sum : ℤ):ℝ) / (scale:ℝ)^2 * u p := by
    induction l with
    | nil => simp [fold]
    | cons x l ih =>
      simp only [fold,List.map_cons,List.sum_cons,Int.cast_add,add_div,add_mul,sum_add_distrib] at *
      rw [ih, ← fl_line, run,sumFrac]
      simp only [div_mul_eq_mul_div]
  exact hh data

theorem collect2 (u : Dir) :
    total (fun e => eq02 (short e) (rounded u e)) = ∑ p, ∑ q, R2 p q * u p * u q := by
  have hh (l : List PairRow) :
      fold l (fun e => eq02 (short e) (rounded u e)) =
        ∑ p, ∑ q, (((l.map fun e => quadM e sites p q).sum : ℤ):ℝ) / (2*(scale:ℝ)^4) * u p * u q := by
    induction l with
    | nil => simp [fold]
    | cons x l ih =>
      simp only [fold,List.map_cons,List.sum_cons,Int.cast_add,add_div,add_mul,sum_add_distrib] at *
      rw [ih, ← fl_quad, flat2]
      simp only [sumFrac,div_mul_eq_mul_div]
  exact hh data

theorem collect3 (u : Dir) :
    total (fun e => eq03 (short e) (rounded u e)) =
        ∑ p, ∑ q, ∑ r, R3 p q r * (u p * u q * u r) := by
  have hh (l : List PairRow) :
      fold l (fun e => eq03 (short e) (rounded u e)) =
        ∑ p, ∑ q, ∑ r, (((l.map fun e => cubicM e sites p q r).sum : ℤ):ℝ) /
          (6*(scale:ℝ)^5) * (u p * u q * u r) := by
    induction l with
    | nil => simp [fold]
    | cons x l ih =>
      simp only [fold,List.map_cons,List.sum_cons,Int.cast_add,add_div,add_mul,sum_add_distrib] at *
      rw [ih, ← fl_cube, flat3]
      simp only [sumFrac,div_mul_eq_mul_div]
  exact hh data

theorem u_abs {u : Dir} (hu : (∑ i, u i ^ 2) = 1) (p : C) : |u p| ≤ 1 := by
  have h := single_le_sum (f:=fun i => u i^2) (fun i _ => sq_nonneg _) (mem_univ p)
  rw [hu] at h
  rw [abs_le]
  constructor <;> nlinarith

theorem linear_gap {u : Dir} (hu : (∑ i, u i ^ 2) = 1)
    {a : ℝ} {A : C → ℤ} {H : C → ℤ} {d : ℤ}
    (hd : 0 < (d:ℝ)) (ha : ∀ p, |A p| ≤ 3*scale)
    (hn : ∀ p, near d (A p) (H p))
    (hv : (∑ p, (H p:ℝ)/d * u p) = a) (hb : |a| ≤ 6) :
    Gap a (run u A / scale) 7 19 := by
  have hp (p : C) : Gap (u p) (u p) 1 0 := ⟨u_abs hu p,u_abs hu p,by simp⟩
  have h := Gap.sum _ _ (fun p : C => (Gap.near1 hd (ha p) (hn p)).mul (hp p))
  rw [hv] at h
  unfold run
  simp only [sumFrac,div_mul_eq_mul_div] at h ⊢
  exact (h.shrink hb (by norm_num [scale])).keep (by norm_num) (by norm_num)

end
end Thomson.EarlyJet.Packed
