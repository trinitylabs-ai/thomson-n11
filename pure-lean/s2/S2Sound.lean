import BatchPairIdealDone
import S2Core
import BatchPairPort
import BatchPairMixed
import GridSound

/-! Domain-free semantics. Each large matrix is priced once, before p is known. -/
namespace Thomson.R731.Sq
open Thomson.Radix Thomson.Radix.Collection Thomson.PairModel Thomson.Sem
open Thomson.FixedRows.B6 Thomson.Radix.Collection.B6
open Finset
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem neg_price (x : ℕ → ℝ) (s : Arm) : price x (negA s) = -price x s := by
  simp [price,negA,value_scale,neg_div]

theorem abs_value (x : ℕ → ℝ) (hx : ∀ i, |x i| ≤ 1) (v : Vec) :
    |value x v| ≤ mass v := by
  induction v with
  | nil => simp [value,mass]
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    rw [value,mass,Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, Nat.cast_natAbs,Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

theorem bound {d c : ℕ} {v : List Arm} (ck : debit d c v) (x : ℕ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) : total x v ≤ (c : ℝ)/100000000 := by
  have H := (le_abs_self _).trans (abs_value x hx (merge d v))
  rw [merge_eval x d v ck.2.1] at H
  have hh : (mass (merge d v) : ℝ)*100000000 ≤ (d:ℝ)*c := by exact_mod_cast ck.2.2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ck.1 : (0:ℝ) < d)
  rw [← mul_div_assoc]
  exact H.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr hh)

theorem supportDX {p : Configuration 11} {e : Edge} {m : ℝ} {a : Window}
    (h : Support a p m e) : ∀ i, |DX p e i| ≤ 1 := by
  intro i
  rw [DX,withOne]
  split
  · norm_num
  next hz =>
    have he : Dval p e i = Mode.eval a p e (d16Mode e i) := by
      unfold Dval d16Mode
      split_ifs <;> rfl
    rw [he]
    exact mode_abs h _

theorem sample_bound {p : Configuration 11} (hp : OnUnitSphere p) (i : ℕ) :
    |Four.sample p i| ≤ 1 := by
  apply orbit_le (by decide : 3 ≤ 11)
  intro u
  have o (i j : Fin 3) (k : ℕ) : |Thomson.Mix.factorT p u i j k| ≤ 1 :=
    cheb_abs_le _ (abs_le.mpr (dot_bounds (hp _) (hp _))) k
  rw [Thomson.Mix.tripleTerm,abs_mul,abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (o _ _ _) (abs_nonneg _) (o _ _ _)) (abs_nonneg _) (o _ _ _)

theorem send_value (p : Configuration 11) (e : Edge) (i : ℕ) (hi : accept i = true) :
    value (Mixed.arg p) (send i) = (2:ℝ)^16 * DX p e i := by
  by_cases h : i = 0
  · subst i
    simp [send,value,Mixed.arg_one,DX,withOne]
    norm_num
  rw [send,if_neg h]
  exact Mixed.sendD_eval p e i (by simpa [accept,h] using hi)

theorem recode_value (p : Configuration 11) (v : Vec)
    (hv : v.all (fun a => decide (a.1%25 ≤ 16)) = true) :
    value (Mixed.arg p) (recode v) = value (Four.sample p) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    have h : Mixed.arg p (shiftKey i) = Four.sample p i := by
      rw [shiftKey,Four.sample,Four.tr24]
      simp only [mul_comm 17]
      exact Mixed.arg_pack p (i/325) (i/25%13) (i%25) (by omega) hv.1
    change (c:ℝ) * Mixed.arg p (shiftKey i) + value (Mixed.arg p) (recode v) = _
    rw [h,ih hv.2,value]

theorem transfer (p : Configuration 11) (e : Edge) {x y : Arm} (h : cross x y) :
    price (DX p e) x = price (Four.sample p) y := by
  obtain ⟨hd,hy,ha,hb,hc⟩ := h
  have he := Ideal.agrees_eval hc (Mixed.arg p)
  rw [Ideal.sorted_eval,Mixed.send_eval (f:=accept) ha (send_value p e),recode_value p _ hb] at he
  rw [price,price,hy,Nat.cast_mul,← he]
  push_cast
  ring_nf

theorem leg_unpivot (p : Configuration 11) (hc : NoCollisions p) (v : Vec) :
    value (nu p) (sortedPush replace0 v) = value (Curve.arg p) v := by
  unfold sortedPush
  rw [Ideal.sorted_eval]
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨i,c⟩ := a
    unfold Mixed.push at ih ⊢
    rw [List.flatMap_cons,value_append,value_scale,ih,value]
    cases i with
    | zero => simp [replace0,Curve.arg,value,nu_one hc]
    | succ k => cases k <;> simp [replace0,Curve.arg,value]

theorem singles {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (i : ℕ) (hi : decide (i ≤ 24) = true) :
    value (nu p) (inject1 i) = (8:ℝ)^24 * Four.sample p i := by
  have h : i ≤ 24 := of_decide_eq_true hi
  rw [inject1,value_scale,Port.phi_nu hs hc _ h, Four.sample,Four.tr24,
    show i/325=0 by omega, show i/25%13=0 by omega,show i%25=i by omega]
  push_cast
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem single_price {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    {s : Arm} (h : s.2.all (fun a => decide (a.1 ≤ 24)) = true) :
    price (nu p) (s.1*8^24, sortedPush inject1 s.2) = price (Four.sample p) s := by
  change value (nu p) (sortedPush inject1 s.2) / ((s.1*8^24:ℕ):ℝ) = _
  rw [sortedPush,Ideal.sorted_eval,Mixed.send_eval (f:=fun i => decide (i≤24)) h (singles hs hc),price]
  push_cast
  ring_nf

theorem pay_curve {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    {Q : ℕ} {W : ℕ → ℕ} {v : Vec} (h : 0 < Q ∧ certificate Curve.bW (Curve.combine W Curve.costs) v) :
    0 ≤ price (nu p) (Curve.scaleL * Q, sortedPush replace0 v) := by
  change 0 ≤ value (nu p) (sortedPush replace0 v) / ((Curve.scaleL * Q : ℕ):ℝ)
  rw [leg_unpivot p hc,Nat.cast_mul]
  exact Curve.positive hs hc h

theorem polynomial {p : Configuration 11} {m : ℝ} {e : Edge} {w : Window}
    (hp : Support w p m e) (cap : (w.b:ℝ) ≤ 0.566898)
    {cs : List ℤ} {bs : List ℤ}
    (ck : GridPoly.chain (poly cs).num 1000001 (-70000) bs = true) :
    0 ≤ value (nu p) (consecutive 0 cs) := by
  rw [Curve.nu_eval]
  apply div_nonneg _ (by norm_num)
  refine sum_nonneg fun f hf => div_nonneg ?_ (d_pos hp.separated hf).le
  have hdot : dt p f ≤ 0.566898 := (hp.maxDot.2 f.1 f.2 (edge_mem.mp hf)).trans
    (hp.feasible.2.trans cap)
  have hl : 0.93 ≤ d p f := by nlinarith [d_sq hp.unit f,d_pos hp.separated hf]
  let x := (d p f-1)*1000000
  have ha : ((-70000:ℤ):ℝ) ≤ x := by unfold x; push_cast; linarith
  have hb : x < ((1000001:ℤ):ℝ) := by unfold x; push_cast; linarith [d_le hp.unit f]
  have hv : 0 ≤ GridPoly.ev (poly cs) x :=
    div_nonneg (GridPoly.chain_sound _ _ _ _ ck x ha hb) (GridPoly.den_pos _).le
  have ht : MarkedChord.Cheb (d p f-1) (Curve.trig (d p f-1)) :=
    ⟨rfl,rfl,fun k => by simp only [Curve.trig,cheb_succ_succ]⟩
  rw [poly,GridPoly.ev_frac _ _ (by decide),GridPoly.ev_x _ (by decide),
      show x/((1000000:ℕ):ℝ) = d p f-1 by dsimp [x]; norm_num,
      MarkedChord.power_eval ht,Nat.cast_one,div_one] at hv
  rw [consecutive_eval]
  exact hv
end
end Thomson.R731.Sq
#print axioms Thomson.R731.Sq.transfer
#print axioms Thomson.R731.Sq.polynomial
