import PriceScalarSound
namespace Thomson.Radix.Small
open Collection Thomson.PairModel Thomson.PairEdge Thomson.FixedRows
open Thomson.FixedRows.B6 Thomson.FixedRows.B6.Bank GridPoly MarkedChord Finset
open Collection.B6 (DX)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def pay (a : Packet) (r : ℝ) :=
  (evalChunk (trig0 (r-1)) 0 a.da / r) / a.den +
    (evalChunk (trig0 (r-1)) 0 a.ta / r) / a.den
def special (a : Packet) (w : Window) (r : ℝ) :=
  ((a.k0:ℝ) + (w.lo:ℝ)/r * evalChunk (trig0 (w.z r)) 1 a.mark) / a.den
def floor (a : Packet) := (a.floor:ℝ)/a.scale

theorem common_ev {a : Packet} (hd : 0 < a.den) {r : ℝ} (hr : 0 < r) :
    ev a.common (Q*r) = r * pay a r := by
  rw [Packet.common,ev_plus,ev_frac _ _ hd,ev_frac _ _ hd,normal,
    power_eval (tok _),power_eval (tok _),pay]
  have dd : (0:ℝ)<a.den := Nat.cast_pos.mpr hd
  field_simp
  <;> ring

theorem marked_ev {a : Packet} (hd : 0 < a.den) {w : Window} (h : Aligned w a.L a.H)
    (lh : a.L < a.H) {r : ℝ} (hr : 0 < r) :
    ev a.markedPrice (Q*r) = r * special a w r := by
  rw [Packet.markedPrice,ev_plus,ev_prod,edge_val,ev_c _ _ hd,selected_value h lh hd,special]
  have dd : (0:ℝ)<a.den := Nat.cast_pos.mpr hd
  field_simp
  <;> ring

theorem lower_grid {w : Window} {a : Packet} (h : Aligned w a.L a.H)
    {r : ℝ} (hl : (w.lo:ℝ) ≤ r) : ((a.L:ℤ):ℝ) ≤ Q*r := by
  rw [h.1] at hl
  push_cast at hl ⊢
  rw [mul_comm]
  exact (div_le_iff₀ qp).mp hl

theorem ord_price {a : Packet} {w : Window} {cuts : List ℤ} (hc : a.ord cuts)
    (hd : 0 < a.den) (hp : 0 < a.scale) (h : Aligned w a.L a.H)
    {r : ℝ} (hr : 0 < r) (hl : (w.lo:ℝ) ≤ r) (hu : r ≤ 2) :
    floor a ≤ pay a r := by
  have hx := grid_pay a.ordinary _ _ hc (lower_grid h hl) (by
    push_cast; linarith only [mul_le_mul_of_nonneg_left hu qp.le])
  rw [Packet.ordinary,ev_minus,common_ev hd hr,ev_prod,edge_val,ev_c _ _ hp] at hx
  exact (mul_le_mul_iff_right₀ hr).mp (sub_nonneg.mp hx)

theorem sel_price {a : Packet} {w : Window} {cuts : List ℤ} (hc : a.sel cuts)
    (hd : 0 < a.den) (hp : 0 < a.scale) (h : Aligned w a.L a.H) (lh : a.L < a.H)
    {r : ℝ} (hr : 0 < r) (hl : (w.lo:ℝ) ≤ r) (hu : r ≤ w.hi) :
    0 ≤ pay a r + 55 * special a w r + 54 * floor a := by
  rw [h.2] at hu
  push_cast at hu
  have ht := (le_div_iff₀ qp).mp hu
  have hx := grid_pay a.selected _ _ hc (lower_grid h hl) (by push_cast;linarith only [ht])
  rw [Packet.selected,ev_plus,ev_plus,common_ev hd hr,ev_prod,ev_c _ _ (by decide),
    marked_ev hd h lh hr,ev_prod,ev_c _ _ (by decide),ev_prod,edge_val,ev_c _ _ hp] at hx
  push_cast at hx
  apply (mul_nonneg_iff_of_pos_left hr).mp
  unfold floor
  linarith only [hx]

theorem sum_arms {a : Packet} {s u v : Arm} (lk : a.links s u v) (p : Config) (e : Edge)
    (w : Window) :
    Collection.price (DX p e) s + Collection.price (Free.y w p e) u + Collection.price (Free.y w p e) v =
      (∑ j ∈ edges, pay a (d p j)) / 55 + special a w (d p e) := by
  obtain ⟨_,_,_,hd,ht,hm,ds,ts⟩ := lk
  have hd' := tested (DX p e) ds
  have ht' := tested (Free.y w p e) ts
  simp only [Collection.total,Collection.price,value_scale,priceD hd,priceT ht hm,Int.cast_neg,Int.cast_one] at hd' ht'
  simp only [Collection.price,pay,special,sum_add_distrib,← sum_div]
  rw [add_div,div_right_comm _ (a.den:ℝ),div_right_comm _ (a.den:ℝ),← nu_avg,← nu_avg]
  linear_combination hd' + ht'

theorem charge {a : Packet} {s u v : Arm} {cuts oc : List ℤ}
    (lk : a.links s u v) (hc : a.ord oc) (ht : a.sel cuts)
    {w : Window} (hw : w.ok) (align : Aligned w a.L a.H)
    {p : Config} {e : Edge} {m : ℝ} (z : Support w p m e) :
    0 ≤ Collection.price (DX p e) s + Collection.price (Free.y w p e) u + Collection.price (Free.y w p e) v := by
  have rest : (∑ _j ∈ edges.erase e, floor a) ≤ (∑ j ∈ edges.erase e, pay a (d p j)) := by
    apply sum_le_sum
    intro j hj
    have hj' := (mem_erase.mp hj).2
    exact ord_price hc lk.1 lk.2.1 align (d_pos z.separated hj')
      (chord_floor hw z.unit z.maxDot z.feasible.2 hj') (d_le z.unit j)
  have pick := sel_price ht lk.1 lk.2.1 align lk.2.2.1 (d_pos z.separated z.edge)
      (chord_floor hw z.unit z.maxDot z.feasible.2 z.edge) (chord_ceil hw z.unit z.feasible.1 z.marked)
  rw [sum_const,card_erase_of_mem z.edge,edge_count,nsmul_eq_mul] at rest
  norm_num at rest
  rw [sum_arms lk,← add_sum_erase _ _ z.edge]
  linarith only [pick,rest]
end
end Thomson.Radix.Small
#print axioms Thomson.Radix.Small.charge
