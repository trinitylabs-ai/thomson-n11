import PriceScalarMain
import PriceSiteBound
namespace Thomson.Radix.Small
open Collection Thomson.PairModel Thomson.PairEdge Thomson.FixedRows
open Thomson.FixedRows.B6 Thomson.FixedRows.B6.Bank GridPoly MarkedChord Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def Site.f (a : Site) (m x z : ℝ) :=
  Joint.readR a.offset m + evalChunk (Third.fn m x z) 0 a.coeff / a.den

theorem offset_eq {a : Site} {l h : ℕ} {b : Arm} (ht : a.ok l h b)
    {w : Window} (ha : Aligned w l h) (lh : l < h) {p : Config}
    (s : OnUnitSphere p) (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) :
    ((a.base:ℝ) + (w.lo:ℝ) / d p e * evalChunk (trig0 (w.z (d p e))) 1 a.mark) / a.den =
      Joint.readR a.offset (dt p e) := by
  have hr := d_pos hc he
  have hh := zeros _ _ ht.2.2.2.2.2 (Q*d p e)
  have hs : ev dotGrid (Q*d p e) = dt p e := by
    rw [dotGrid,ev_minus,ev_prod,ev_prod,ev_c _ _ (by decide),ev_c _ _ (by decide),edge_val,← pow_two,d_sq s]
    norm_num; ring
  rw [Site.offsetForm,ev_plus,ev_prod,edge_val,ev_c _ _ ht.1,selected_value ha lh ht.1,
    ev_prod,edge_val,ev_frac _ _ ht.2.1,hs] at hh
  have h₁ := congrArg (fun a : ℝ => a/d p e) hh
  dsimp only at h₁
  rw [add_div,mul_div_cancel_right₀ _ hr.ne',mul_div_cancel_left₀ _ hr.ne'] at h₁
  unfold Joint.readR
  linear_combination h₁

theorem sites_price {a : Site} {l h : ℕ} {b : Arm} (ht : a.ok l h b)
    {w : Window} (ha : Aligned w l h) (lh : l < h) {p : Config}
    (s : OnUnitSphere p) (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) :
    Collection.price (Free.y w p e) b =
      (∑ i ∈ sites e.1 e.2, a.f (dt p e) (dt p (e.1,i)) (dt p (e.2,i))) / 9 := by
  have hv := tested (Free.y w p e) ht.2.2.2.2.1
  have hj := Third.avg p he 0 a.coeff (by have := ht.2.2.2.1;omega)
  have hm : value (Free.y w p e) (seq id 649 a.coeff) =
      evalChunk (withOne (Tval p e)) 649 a.coeff := by
    rw [seq_eval]
    simpa only [one_mul] using chunkEquiv (Free.y w p e) (withOne (Tval p e)) 649 649 1 a.coeff
      (fun j _ => by rw [one_mul]; exact Free.ty _ _ _ (Or.inr (by omega)))
  simp only [Collection.total,Collection.price,value_scale,Int.cast_neg,Int.cast_one] at hv
  rw [Site.row,value,value_append,hm,marked_chunk _ _ _ _ ht.2.2.1,
    show Free.y w p e 0 = 1 from rfl,mul_one] at hv
  have hs := offset_eq ht ha lh s hc he
  simp only [Site.f,sum_add_distrib,sum_const,nsmul_eq_mul,site_count he,← sum_div]
  push_cast
  change evalChunk (withOne (Tval p e)) 649 a.coeff = _ at hj
  rw [hj] at hv
  unfold Collection.price
  linear_combination hv + hs

theorem paid_site {a : Site} {l h : ℕ} {b : Arm} (ht : a.ok l h b)
    {w : Window} (ha : Aligned w l h) (lh : l < h)
    {p : Config} {e : Edge} {m : ℝ} (z : Support w p m e)
    (pos : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → 0 ≤ a.f m x y) :
    0 ≤ Collection.price (Free.y w p e) b := by
  rw [sites_price ht ha lh z.unit z.separated z.edge,z.marked]
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro i _
  exact pos _ _ (abs_le.mpr (dot_bounds (z.unit _) (z.unit _)))
    (abs_le.mpr (dot_bounds (z.unit _) (z.unit _)))
end
end Thomson.Radix.Small
#print axioms Thomson.Radix.Small.paid_site
