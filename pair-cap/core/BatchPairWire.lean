import PairModelWireRaw
import BatchPairMixed
import BatchPairVectors

-- Begin PairModelWireSound.lean

namespace Thomson.Radix.Wire
open Collection Thomson.PairModel Thomson.PairEdge Thomson.Sem Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200

def tape (w : Window) (p : Config) (e : Edge) :=
  withOne (fun j => Mode.eval w p e (t24Mode e j))

def Fits (u : Data) (w : Window) := w.lo = (u.L : ℚ)/Q ∧ w.hi = (u.H : ℚ)/Q
instance (u : Data) (w : Window) : Decidable (Fits u w) := by unfold Fits; infer_instance

theorem sorted (x : ℕ → ℝ) (u : Vec) : value x (sort u) = value x u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨i,c⟩ := a
    rw [sort,join_eval,ih,value,value,value,add_zero]

theorem same_eval {u v : Vec} (h : same u v) (x : ℕ → ℝ) : value x u = value x v := by
  have ht := zero_eval x _ h
  rw [join_eval,sorted,sorted,value_scale] at ht
  push_cast at ht
  linarith only [ht]

theorem mul2_eval (z : ℝ) (x y : Vec) :
    value (Curve.trig z) (mul2 x y) =
      2 * value (Curve.trig z) x * value (Curve.trig z) y := by
  have hs (i : ℕ) (c : ℤ) (v : Vec) :
      value (Curve.trig z) (v.flatMap fun a =>
        scale (c*a.2) (Curve.products i a.1)) =
      2*c*Curve.trig z i * value (Curve.trig z) v := by
    induction v with
    | nil => simp [value]
    | cons a v ih =>
      obtain ⟨j,b⟩ := a
      rw [List.flatMap_cons,value_append,ih,value_scale,Curve.products_eval,value]
      push_cast
      ring
  induction x with
  | nil => simp [mul2,value]
  | cons a x ih =>
    obtain ⟨i,c⟩ := a
    unfold mul2 at ih ⊢
    rw [List.flatMap_cons,value_append,ih,hs,value]
    ring

theorem qpos : (0:ℝ) < Q := Nat.cast_pos.mpr (by decide +kernel)

theorem line_eq {u : Data} {w : Window} (hw : w.ok) (h : Fits u w) (r : ℝ) :
    (u.L:ℝ)+u.H+((u.H:ℝ)-u.L) * w.z r = 2*Q*r := by
  have e := center_eq hw r
  simp only [centerQ,halfQ,h.1,h.2] at e
  push_cast at e
  have hq := qpos
  field_simp at e
  linear_combination e

theorem line_eval {u : Data} {w : Window} (hw : w.ok) (h : Fits u w) (r : ℝ) :
    value (Curve.trig (w.z r)) u.line = 2*Q*r := by
  simp only [Data.line,value,Int.cast_add,Int.cast_natCast,Int.cast_sub,Curve.trig,
    cheb,mul_one,add_zero]
  exact line_eq hw h _

theorem sq_eval {u : Data} {w : Window} (hw : w.ok) (h : Fits u w) {p : Config}
    (hs : OnUnitSphere p) (e : Edge) :
    2 * value (Curve.trig (w.z (d p e))) u.sq = S * dt p e := by
  rw [Data.sq,value,value_scale,mul2_eval,line_eval hw h,show Curve.trig _ 0 = 1 by rfl]
  unfold S
  push_cast
  linear_combination (-16 * (Q:ℝ)^2) * d_sq hs e

theorem mark_eval {u : Data} {w : Window} (hu : valid u) (hw : w.ok)
    (h : Fits u w) {p : Config} (hs : OnUnitSphere p) (e : Edge) (k : ℕ) (hk : k ≤ 4) :
    value (Curve.trig (w.z (d p e))) (u.mark k) =
      (S:ℝ)^k * (2*Q*d p e) * cheb k (dt p e) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [hu.2.2.1,line_eval hw h,cheb]
    | 1 =>
      rw [← sound hu.2.2.2.1,mul2_eval,line_eval hw h,sq_eval hw h hs]
      simp only [cheb,pow_one]
      ring
    | i+2 =>
      rw [← sound (hu.2.2.2.2 ⟨i,by omega⟩),Data.step,value_append,value_scale,value_scale,
        mul2_eval,sq_eval hw h hs,ih (i+1) (by omega) (by omega),ih i (by omega) (by omega),
        cheb_succ_succ,pow_add,pow_add]
      push_cast
      ring

theorem tape_marked (w : Window) (p : Config) (e : Edge)
    (k : ℕ) (hk : 0 < k) (hu : k ≤ 49) :
    tape w p e (599+k) = (w.lo:ℝ) * (Curve.trig (w.z (d p e)) k / d p e) := by
  rw [tape,withOne,if_neg (by omega),t24Mode,if_neg (by omega),if_pos (by omega),
    show 599+k-599 = k by omega]
  rfl

theorem recode_eval {u : Data} {w : Window} (hw : w.ok) (h : Fits u w) {p : Config}
    (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) (k : ℕ) (hk : k ≤ 49) :
    value (tape w p e) (u.recode k) =
      (((u.H:ℝ)+u.L)*u.L / (Q*d p e)) * Curve.trig (w.z (d p e)) k := by
  have hd := d_pos hc he
  have hq := qpos
  by_cases h0 : k = 0
  · have h1 : tape w p e 600 = (w.lo:ℝ) * (w.z (d p e) / d p e) :=
      tape_marked w p e 1 (by decide) (by decide)
    rw [Data.recode,if_pos h0,value,value,value,h1,h.1,h0,show tape w p e 0 = 1 by rfl,
      show Curve.trig _ 0 = 1 by rfl]
    push_cast
    field_simp
    linear_combination -(u.L:ℝ)*line_eq hw h (d p e)
  rw [Data.recode,if_neg h0,value,value,tape_marked w p e k (by omega) hk,h.1]
  push_cast
  ring

theorem marked_eval {u : Data} {w : Window} (hu : valid u) (hw : w.ok) (h : Fits u w)
    (cover : covered u) {p : Config} (hs : OnUnitSphere p)
    (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) (k : ℕ) (hk : k ≤ 4) :
    value (tape w p e) (u.marked k) =
      (S:ℝ)^4 * u.factor * cheb k (dt p e) := by
  rw [Data.marked,value_scale,Mixed.send_eval (f:=fun i => decide (i ≤ 49)) (cover ⟨k,by omega⟩).1
    (fun i hi => recode_eval hw h hc he i (of_decide_eq_true hi)),mark_eval hu hw h hs e k hk]
  have hd := d_pos hc he
  have hq := qpos
  unfold Data.factor
  push_cast
  calc
    _ = (S:ℝ)^(4-k) * (S:ℝ)^k * ((u.H+ (u.L:ℝ)) * 2*u.L) * cheb k (dt p e) := by
      field_simp
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hk]

theorem glob_aux (w : Window) (p : Config) (e : Edge) (v : Vec)
    (h : v.all (fun a => decide (a.1 ≤ 49)) = true) :
    value (tape w p e) (v.map fun a => (if a.1 = 0 then 0 else 550+a.1,a.2)) =
      value (Curve.arg p) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,value,value,ih (by simpa only [decide_eq_true_eq] using h.2),
      ← Curve.localArg_eq w p e i h.1]
    by_cases hi : i = 0
    · simp only [hi,if_pos,Curve.localArg,show tape w p e 0 = 1 by rfl]
    rw [if_neg hi,Curve.localArg,if_neg hi,tape,withOne,if_neg (by omega)]

theorem margin_eval {u : Data} {w : Window} (cover : covered u) {p : Config} (hs : OnUnitSphere p)
    (hc : NoCollisions p) (e : Edge) (k : ℕ) (hk : k ≤ 4) :
    value (tape w p e) (u.margin k) =
      u.width * applySeries (nu p) (pairPoly 1 1 k) := by
  rw [Data.margin,value_scale,glob,glob_aux w p e _ (cover ⟨k,by omega⟩).2,
    Curve.pivot_eval hc,Mixed.polar_nu hs hc k (by omega),mixed_one hs hc]
  unfold Data.width
  push_cast
  have h : (8:ℝ)^(4-k)*8^k=8^4 := by rw [← pow_add,Nat.sub_add_cancel hk]
  linear_combination ((S:ℝ)^4 * u.factor * applySeries (nu p) (pairPoly 1 1 k)) * h

theorem inc_eval (w : Window) (p : Config) {e : Edge} (he : e ∈ edges)
    (k : ℕ) (hk : k ≤ 4) :
    tape w p e (incident k) = incidentMoment p e k := by
  cases k with
  | zero => rw [incident_zero p he]; rfl
  | succ k =>
    rw [incident,if_neg (by omega),tape,withOne,if_neg (by omega),
      show 648+(k+1)=649+k by omega]
    exact incident_slot p w he k (by omega)

theorem row_eval {u : Data} {w : Window} (hu : valid u) (hw : w.ok)
    (h : Fits u w) (cover : covered u) {p : Config} (hs : OnUnitSphere p)
    (hc : NoCollisions p) {e : Edge} (he : e ∈ edges) (k : ℕ) (hk : k ≤ 4) :
    value (tape w p e) (u.row k) =
      (55 * (u.width:ℝ)) * untouchedMoment p e k := by
  have hv : applySeries (nu p) (pairPoly 1 1 k) - cheb k (dt p e) / 55 -
      (18/55)*incidentMoment p e k = untouchedMoment p e k := by
    rw [pair_marginal hs hc]
    exact untouched_identity (edge_mem.mp he).ne (fun i j => cheb k (dt p (i,j)))
      (fun a b => congrArg (cheb k) (dot_comm (p a) (p b)))
  rw [Data.row,value_append,value_append,value_scale,value_scale,margin_eval cover hs hc e k hk,
    marked_eval hu hw h cover hs hc he k hk,value,value,inc_eval w p he k hk,← hv]
  unfold Data.width
  push_cast
  ring

theorem payout {u : Data} {w v : Window} (hu : valid u) (hw : w.ok) (h : Fits u w)
    (cover : covered u) {p : Config} {m : ℝ} {e : Edge} (hp : Support v p m e)
    {f : Radix.Factor} {c : Vec} {a : Arm} {b : ℕ}
    (hc : f.valid ∧ certificate b (f.cost Unseen.products) c) (ht : matched u f c a) :
    0 ≤ price (tape w p e) a := by
  have hh := Factor.positive hc.1 Block.untouchedPairs hp (untouchedMoment p e)
    Unseen.products 2 (fun i _ j _ => untouched_product p v e i j) hc.2
  have hl : (0:ℝ) < f.den := Nat.cast_pos.mpr hc.1.1
  have hn := (le_div_iff₀ (show (0:ℝ)< f.den^2 * (↑(2:ℕ):ℝ) by positivity)).mp hh
  rw [zero_mul] at hn
  have ht' := same_eval ht.2.2 (tape w p e)
  rw [value_scale,value_scale,Mixed.send_eval (f:=fun i => decide (i ≤ 4)) ht.2.1
    (fun i hi => row_eval hu hw h cover hp.unit hp.separated hp.edge i (of_decide_eq_true hi))] at ht'
  have hw' : (0:ℝ) < u.width := by
    have hl' := hu.1
    have hs' : 0 < S := by decide +kernel
    unfold Data.width Data.factor
    positivity
  push_cast at ht'
  apply div_nonneg _ (by positivity)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<110 * f.den^2 * u.width by positivity)
  rw [← ht']
  positivity
end
end Thomson.Radix.Wire
#print axioms Thomson.Radix.Wire.payout

-- Begin PairModelWireCases.lean

namespace Thomson.Radix.Wire
open Collection Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Unseen
noncomputable section
set_option maxHeartbeats 1400000

theorem ok6 {p : Config} {m : ℝ} {e : Edge} (h : Support loose p m e) :
    0 ≤ price (Collection.B6.TX p e) arm6 :=
  payout init6.1 wb (by decide +kernel) init6.2 h good6 repr6

theorem ok7 {p : Config} {m : ℝ} {e : Edge} (h : Support w7 p m e) :
    0 ≤ price (tape w7 p e) arm7 :=
  payout init7.1 validBudget7.1 (by decide +kernel) init7.2 h good7 repr7

end
end Thomson.Radix.Wire
#print axioms Thomson.Radix.Wire.ok6
#print axioms Thomson.Radix.Wire.ok7
