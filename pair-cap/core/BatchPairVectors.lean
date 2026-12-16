import PairModelUntouchedRaw
import BatchPairTests
import BatchCore

-- Begin PairModelUntouchedSound.lean

/-! This is the actual final retained PSD block of every marked cell.
The five compressed coordinates are moments of the 36 untouched edges.
Their images use the common reciprocal series, the marked interval series,
and exactly the marked moments 649 through 652. -/
namespace Thomson.PairModel
open Thomson.Sem Thomson.Radix Thomson.Radix.Unseen Finset
noncomputable section
set_option maxHeartbeats 1100000

def untouchedMoment (p : Configuration 11) (e : Edge) (k : ℕ) :=
  (∑ a ∈ untouched e.1 e.2, cheb k (dt p a)) / 110

def incidentMoment (p : Configuration 11) (e : Edge) (k : ℕ) :=
  (∑ i ∈ sites e.1 e.2, (cheb k (dt p (e.1,i)) + cheb k (dt p (e.2,i)))) / 18

def residualMoment (w : Window) (p : Configuration 11) (e : Edge) (k : ℕ) :=
  applySeries (nu p) (pairPoly 1 1 k) -
    applySeries (w.q (d p e)) (pairPoly (centerQ w) (halfQ w) k) / 55 -
    (18/55)*incidentMoment p e k

theorem residual_eq {w : Window} (hw : w.ok) {p : Configuration 11} {m : ℝ} {e : Edge}
    (h : Support w p m e) : residualMoment w p e = untouchedMoment p e := by
  funext k
  rw [residualMoment,pair_marginal h.unit h.separated,
    marked_polar hw h.unit h.separated h.edge]
  exact untouched_identity (edge_mem.mp h.edge).ne (fun i j => cheb k (dt p (i,j)))
    (fun a b => congrArg (cheb k) (dot_comm (p a) (p b)))

theorem site_count {e : Edge} (he : e ∈ edges) : (sites e.1 e.2).card = 9 := by
  have h := removed_count (edge_mem.mp he).ne
  rw [removed,card_image_of_injOn (inj_place (edge_mem.mp he).ne),source,card_product] at h
  simp only [card_univ,Fintype.card_fin] at h
  omega

theorem incident_zero (p : Configuration 11) {e : Edge} (he : e ∈ edges) :
    incidentMoment p e 0 = 1 := by
  simp only [incidentMoment,cheb,sum_const,nsmul_eq_mul,site_count he]
  norm_num

theorem marked_slots (k : ℕ) (hk : k < 4) :
    Layout.atSlot Layout.marked24 k 0 = 0 ∧ Layout.atSlot Layout.marked24 k 1 = 0 ∧
    Layout.atSlot Layout.marked24 k 2 = k+1 := by
  have hh : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> decide +kernel

theorem incident_slot (p : Configuration 11) (w : Window) {e : Edge} (he : e ∈ edges)
    (k : ℕ) (hk : k < 4) :
    Mode.eval w p e (t24Mode e (649+k)) = incidentMoment p e (k+1) := by
  obtain ⟨h0,h1,h2⟩ := marked_slots k hk
  rw [t24Mode,if_neg (by omega),if_neg (by omega),if_pos (by omega),show 649+k-649=k by omega]
  rw [avgMode_eval,Fintype.sum_prod_type]
  simp only [h0,h1,h2,evalMon,Thomson.StarInst.cheb_zero,Fintype.sum_bool,one_mul,mul_one,
    Bool.false_eq_true,if_false,if_true,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
    site_count he,incidentMoment]
  norm_num
  <;> exact sum_attach (sites e.1 e.2) (fun i => cheb (k+1) (dt p (e.1,i)) + cheb (k+1) (dt p (e.2,i)))

theorem untouched_product (p : Configuration 11) (w : Window) (e : Edge)
    (i j : ℕ) :
    (Block.untouchedPairs (w:=w)).entry p e i j =
       value (untouchedMoment p e) (products i j) / (2:ℕ) := by
  simp only [Block.untouchedPairs,products,value,Int.cast_one,one_mul,add_zero,untouchedMoment,
    mat, sum_div,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc,cheb_prod]
  unfold Thomson.Sem.dist
  push_cast
  ring

def unseenPrice (w : Window) (p : Configuration 11) (e : Edge)
    (L : Radix.Factor) (coef : Vec) :=
  value (residualMoment w p e) coef / (L.den^2 * (2:ℝ))

theorem unseen_trace {w : Window} (hw : w.ok) {p : Configuration 11} {m : ℝ} {e : Edge}
    (h : Support w p m e) {L : Radix.Factor} {co : Vec} {b : ℕ}
    (hc : L.valid ∧ certificate b (L.cost products) co) :
    (L.gram (Block.untouchedPairs (w:=w))).trace p e = unseenPrice w p e L co := by
  unfold unseenPrice
  rw [residual_eq hw h]
  simpa only [Nat.cast_ofNat] using
    Radix.Factor.weighted hc.1 (Block.untouchedPairs (w:=w)) p e (untouchedMoment p e)
      products 2 (fun i _ j _ => untouched_product p w e i j) hc.2

theorem unseen_ok {w : Window} (hw : w.ok) {p : Configuration 11} {m : ℝ} {e : Edge}
    (h : Support w p m e) {L : Radix.Factor} {co : Vec} {b : ℕ}
    (hc : L.valid ∧ certificate b (L.cost products) co) : 0 ≤ unseenPrice w p e L co := by
  rw [← unseen_trace hw h hc]
  exact Gram.trace_pos _ h

theorem unseen_seven {w : Window} (hw : w.ok) {p : Configuration 11} {m : ℝ} {e : Edge}
    (h : Support w p m e) :
    0 ≤ unseenPrice w p e F6 C6 ∧ 0 ≤ unseenPrice w p e F7 C7 ∧
    0 ≤ unseenPrice w p e F8 C8 ∧ 0 ≤ unseenPrice w p e F9 C9 ∧
    0 ≤ unseenPrice w p e F10 C10 ∧ 0 ≤ unseenPrice w p e F11 C11 ∧
    0 ≤ unseenPrice w p e F12 C12 :=
  ⟨unseen_ok hw h good6,unseen_ok hw h good7,unseen_ok hw h good8,unseen_ok hw h good9,
     unseen_ok hw h good10,unseen_ok hw h good11,unseen_ok hw h good12⟩
end
end Thomson.PairModel
#print axioms Thomson.PairModel.incident_slot
#print axioms Thomson.PairModel.unseen_seven
