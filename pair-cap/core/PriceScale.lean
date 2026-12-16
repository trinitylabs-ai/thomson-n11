import PriceScalarMain
namespace Thomson.GridPoly
theorem add_num (n : ℤ) (p q : Poly) : add (scale n p) (scale n q) = scale n (add p q) := by
  induction p generalizing q with
  | nil => simp [scale,add]
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change (n*a+n*b) :: add (scale n p) (scale n q) = n*(a+b) :: scale n (add p q)
      rw [ih,mul_add]

theorem map_num (a n : ℤ) (p : Poly) : scale a (scale n p) = scale n (scale a p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change a*(n*c)::scale a (scale n p) = n*(a*c)::scale n (scale a p)
    rw [ih,mul_left_comm a n c]

theorem move_num (a n : ℤ) (p : Poly) : shift a (scale n p) = scale n (shift a p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change shift a (n*c::scale n p) = _
    rw [shift,shift,ih,map_num,← add_num,← add_num]
    simp [scale]

theorem low_num {n : ℤ} (hn : 0 < n) (d : ℤ) (p : Poly) :
    floorOn d (scale n p) = n * floorOn d p := by
  induction p with
  | nil => simp [scale,floorOn]
  | cons c p ih =>
    change floorOn d (n*c::scale n p) = _
    rw [floorOn,floorOn,ih]
    by_cases z : floorOn d p ≤ 0
    · rw [min_eq_right z,min_eq_right (mul_nonpos_of_nonneg_of_nonpos hn.le z)]
      ring
    · rw [min_eq_left (le_of_not_ge z),min_eq_left (mul_nonneg hn.le (le_of_not_ge z))]
      ring

theorem chain_linear {s : Form} {n : ℤ} {q : Poly} {l h : ℤ} {xs : List ℤ}
    (ht : scaled s n q = true) (hc : chain q h l xs = true) : chain s.num h l xs = true := by
  rw [scaled,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  rw [ht.2]
  induction xs generalizing l with
  | nil => exact hc
  | cons b bs ih =>
    rw [chain,Bool.and_eq_true,check,decide_eq_true_eq] at hc ⊢
    rw [move_num,low_num ht.1]
    exact ⟨⟨hc.1.1,mul_nonneg ht.1.le hc.1.2⟩,ih hc.2⟩
end Thomson.GridPoly
#print axioms Thomson.GridPoly.chain_linear
