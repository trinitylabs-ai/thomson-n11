import EarlyJetPrice74Checks
import EarlyJetPrice74
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import ParityBasis
import ShellPhysicalKLSeal
import ShellPhysicalKLMenu

-- body EarlyJetPrice74Mon

/-! Componentwise interpolation on the closed unit cube. One scaled loss
covers shifts of all four linear variables and rational rounding of the price. -/
namespace Thomson.EarlyJet.Price74
open Finset PackedShell.Stencil
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

def Unit (y : Four) := ∀ i, |y i| ≤ 1

theorem mon_mul {x a y b : ℝ} (hx : |x| ≤ 1) (hb : |b| ≤ 1) :
    |x*y-a*b| ≤ |x-a| + |y-b| := by
  rw [show x*y-a*b=(x-a)*b + x*(y-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
    (mul_le_of_le_one_left (abs_nonneg _) hx)

theorem mon_pow {x y d : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x-y| ≤ d) (k : ℕ) :
    |x^k-y^k| ≤ (k:ℝ)*d := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (mon_mul (by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hx) hy).trans (add_le_add ih h)

theorem onePow {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    |x^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
theorem oneMul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x*y| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem mon_le (t : Term) {y : Four} (hy : Unit y) : |t.monomial y| ≤ 1 :=
  oneMul (oneMul (oneMul (onePow (hy _) _) (onePow (hy _) _)) (onePow (hy _) _)) (onePow (hy _) _)

theorem mon_change (t : Term) {y z : Four} (hy : Unit y) (hz : Unit z)
    {d : ℝ} (h : ∀i, |y i-z i| ≤ d) :
    |t.monomial y - t.monomial z| ≤ t.deg*d := by
  have step (i) := mon_pow (hy i) (hz i) (h i)
  simp only [Term.monomial,Term.deg,Nat.cast_add,add_mul]
  refine (mon_mul (oneMul (oneMul (onePow (hy _) _) (onePow (hy _) _))
    (onePow (hy _) _)) (onePow (hz _) _)).trans (add_le_add ?_ (step _ _))
  refine (mon_mul (oneMul (onePow (hy _) _) (onePow (hy _) _)) (onePow (hz _) _)).trans
    (add_le_add ?_ (step _ _))
  exact (mon_mul (onePow (hy _) _) (onePow (hz _) _)).trans (add_le_add (step _ _) (step _ _))

def contribution (y : Four) (s : PackedShell.Stencil.Row) :=
  (s.c:ℝ)/s.d * (y 0^s.i * y 1^s.j * y 2^s.k * y 3^s.l)

theorem price_round {t : Term} {s : PackedShell.Stencil.Row} (ha : Accept t s) (hd : 0 < s.d) :
    |(t.q:ℝ)/B - (s.c:ℝ)/s.d| ≤ (t.rho:ℝ)/B := by
  have hd' : (0:ℝ) < s.d := by exact_mod_cast hd
  have h : (|((t.q*s.d-s.c*B:Int):ℝ)|) ≤ ((t.rho*s.d:Int):ℝ) := by
    have hz := Int.cast_mono (R:=ℝ) ha.2.2.2.2
    simpa only [Int.cast_natCast,Nat.cast_natAbs,Int.cast_abs,Int.cast_id] using hz
  rw [div_sub_div _ _ posB.ne' hd'.ne',abs_div,abs_of_pos (mul_pos posB hd'),
    div_le_iff₀ (mul_pos posB hd'),← mul_assoc,div_mul_cancel₀ _ posB.ne']
  simpa only [Int.cast_sub, Int.cast_mul, mul_comm (s.c:ℝ) (B:ℝ)] using h

theorem evaluate_le {t : Term} {s : PackedShell.Stencil.Row} (ha : Accept t s) (hd : 0 < s.d)
    {y z : Four} (hy : Unit y) (hz : Unit z) (h : ∀ i, |y i-z i| ≤ 19/B) :
    t.eval y ≤ contribution z s + (t.loss:ℝ)/B^2 := by
  have hs := (mul_le_of_le_one_right (abs_nonneg ((t.q:ℝ)/B - (s.c:ℝ)/s.d))
    (mon_le t hz)).trans (price_round ha hd)
  have hx := mul_le_mul_of_nonneg_left (mon_change t hy hz h) (abs_nonneg ((t.q:ℝ)/B))
  rw [← abs_mul] at hs hx
  have hh := (le_abs_self _).trans hs
  have hj := (le_abs_self _).trans hx
  rw [Term.eval,contribution,← ha.1,← ha.2.1,← ha.2.2.1,← ha.2.2.2.1]
  change _ ≤ (s.c:ℝ)/s.d * t.monomial z + _
  simp only [Term.loss,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Nat.cast_natAbs,Int.cast_abs,Int.cast_id]
  rw [abs_div,abs_of_pos posB] at hj
  have he : ((t.rho:ℝ)*B + |(t.q:ℝ)| * t.deg * 19) / (B:ℝ)^2 =
      (t.rho:ℝ)/B + |(t.q:ℝ)| / B * (t.deg * (19/(B:ℝ))) := by
    have hb := posB
    field_simp
  rw [he]
  linarith only [hh,hj]

end
end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.evaluate_le
-- body EarlyJetPrice74Coeff

/-! Expose the linear part before taking a norm. In particular, there
is a single gradient residual, not fifty-five independent residuals. -/
namespace Thomson.EarlyJet.Price74
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

theorem scale_monomial (t : Term) (y : Four) (r : ℝ) :
    t.eval (fun i => r*y i) = r^t.deg * t.eval y := by
  simp only [Term.eval,Term.monomial,Term.deg,mul_pow,pow_add]
  ring

theorem axis_monomial (t : Term) (y : Four) (ht : t.deg=1) :
    t.monomial y = y t.axis := by
  have h :
      (t.a=1 ∧ t.b=0 ∧ t.c=0 ∧ t.d=0) ∨
      (t.a=0 ∧ t.b=1 ∧ t.c=0 ∧ t.d=0) ∨
      (t.a=0 ∧ t.b=0 ∧ t.c=1 ∧ t.d=0) ∨
      (t.a=0 ∧ t.b=0 ∧ t.c=0 ∧ t.d=1) := by unfold Term.deg at ht;omega
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  all_goals simp [Term.monomial,Term.axis,a,b,c,d]

theorem degree_zero (t : Term) (y : Four) :
    t.level y 0 = (t.fixed:ℝ)/B := by
  by_cases ht : t.deg=0
  · have h : t.a=0 ∧ t.b=0 ∧ t.c=0 ∧ t.d=0 := by unfold Term.deg at ht;omega
    simp [Term.level,Term.fixed,Term.eval,Term.monomial,ht,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · simp [Term.level,Term.fixed,ht]

theorem degree_one (p : Local) (x : Dir) (t : Term) :
    t.level (p.y x) 1 = (∑ j, (t.first p j:ℝ)*x j) / B^2 := by
  by_cases ht : t.deg=1
  · simp only [Term.level,ht,if_true,Term.eval,axis_monomial t _ ht,Local.y,
      Term.first,Int.cast_mul,mul_sum,sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  · simp [Term.level,Term.first,ht]

theorem degree_all (t : Term) (y : Four) (r : ℝ) (ht : t.deg≤6) :
    t.eval (fun i => r*y i) =
      t.level y 0 + r*t.level y 1 + r^2 * Blossom.normalized (t.level y) r := by
  rw [scale_monomial]
  have h : t.deg=0 ∨ t.deg=1 ∨ t.deg=2 ∨ t.deg=3 ∨ t.deg=4 ∨ t.deg=5 ∨ t.deg=6 := by omega
  rcases h with h|h|h|h|h|h|h <;> norm_num [Term.level,Blossom.normalized,h] <;> ring

theorem degree_sum (p : Local) (x : Dir) (r : ℝ) (ts : List Term)
    (h : ∀ t∈ts, t.deg≤6) :
    (ts.map fun t => t.eval (fun i => r*p.y x i)).sum =
      (((ts.map Term.fixed).sum:Int):ℝ) / B +
      r*((∑ j, (((ts.map fun t => t.first p j).sum:Int):ℝ)*x j) / B^2) +
      r^2 * Blossom.normalized (fun k => (ts.map fun t => t.level (p.y x) k).sum) r := by
  induction ts with
  | nil => simp [Blossom.normalized]
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,degree_all _ _ _ (h t (by simp)),degree_zero,
      degree_one,ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))]
    simp only [Blossom.normalized,List.map_cons,List.sum_cons,Int.cast_add,add_mul,sum_add_distrib]
    ring

def Local.total (p : Local) (x : Dir) (r : ℝ) :=
  (p.terms.map fun t => t.eval (fun i => r*p.y x i)).sum

theorem total_eq (p : Local) (x : Dir) (r : ℝ) (h : ∀ t∈p.terms, t.deg≤6) :
    p.total x r =
      (p.fixed:ℝ) / B + r*((∑ j, (p.first j:ℝ)*x j) / B^2) +
      r^2 * Blossom.normalized (p.level x) r := degree_sum p x r p.terms h

end
end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.total_eq
namespace Thomson.EarlyJet.Price74
open Finset

theorem scale_y (p : Local) (x : Dir) (z : ℝ) :
    p.y (fun i => z*x i) = fun j => z*p.y x j := by
  funext j
  simp only [Local.y,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem scale_term (t : Term) (y : Four) (z : ℝ) (k : ℕ) :
    t.level (fun j => z*y j) k = z^k*t.level y k := by
  by_cases h : t.deg=k
  · simp only [Term.level,if_true,scale_monomial,h]
  · simp only [Term.level,if_neg h,mul_zero]

theorem scale_level (p : Local) (x : Dir) (z : ℝ) (k : ℕ) :
    p.level (fun i => z*x i) k = z^k*p.level x k := by
  unfold Local.level
  rw [scale_y]
  induction p.terms with
  | nil => simp
  | cons t ts ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,scale_term,ih,mul_add]

theorem scale_c (d : Fin 55 → Local) (x : Dir) (z : ℝ) (k : ℕ) :
    c d (fun i => z*x i) k = z^k*c d x k := by
  simp only [c,scale_level,mul_sum]

end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.scale_c
-- body EarlyJetPrice74Agg

/-! Collect the constant and all nineteen gradient components before
charging the budget. Only the higher-order terms go to the Gram verifier. -/
namespace Thomson.EarlyJet.Price74
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

theorem sum_castZ {n : ℕ} (f : Fin n → Int) :
    ((Frame33.Norm.total f:Int):ℝ) = ∑ i, (f i:ℝ) := by
  unfold Frame33.Norm.total
  rw [← Fin.sum_univ_def, Int.cast_sum]

theorem total_all (d : Fin 55 → Local) (x : Dir) (r : ℝ)
    (hd : ∀ n, ∀t∈(d n).terms, t.deg ≤ 6) :
    (∑ n, (d n).total x r) =
    (fixed d:ℝ)/B + r*((∑ j,(grad d j:ℝ)*x j)/B^2) +
    r^2*Blossom.normalized (c d x) r := by
  have step (n) := total_eq (d n) x r (hd n)
  have lin : (∑ n, ∑ j, ((d n).first j:ℝ)*x j) = ∑ j,(grad d j:ℝ)*x j := by
    rw [sum_comm]
    simp only [grad,sum_castZ,sum_mul]
  simp only [step,sum_add_distrib,← sum_div,← mul_sum,lin,
    fixed,sum_castZ,c,Blossom.normalized]

theorem budget_cast {d : Fin 55 → Local} (hf : Fees d) :
    (40596450508190617:ℝ)/10^15 + 33/10^11 - 138/10^6 ≤
      (fixed d:ℝ)/B - ((linear d:ℝ)+totalLoss d)/B^2 := by
  have h : ((40596450508190617:ℝ) + 33*10^4 - 138*10^9) * (B:ℝ)^2 ≤
    ((fixed d:ℝ)*B - linear d - totalLoss d) * 10^15 := by
    unfold Fees at hf
    exact_mod_cast hf
  norm_num [B] at h ⊢
  linarith only [h]

theorem grad_bound (d : Fin 55 → Local) (x : Dir) (hx : ∀ j, |x j| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    -(linear d:ℝ)/B^2 ≤ r*((∑ j,(grad d j:ℝ)*x j)/B^2) := by
  have h : |r*(∑j,(grad d j:ℝ)*x j)| ≤ (linear d:ℝ) := by
    rw [abs_mul,abs_of_nonneg hr]
    apply (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [linear,sum_castZ,Nat.cast_natAbs,Int.cast_abs,Int.cast_id]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_le.mp h).1 (sq_nonneg _)

theorem gate {d : Fin 55 → Local} (hf : Fees d)
    (hd : ∀ n, ∀t∈(d n).terms, t.deg ≤ 6)
    {x : Dir} (hx : ∀ j, |x j| ≤ 1)
    {r E : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (he : (∑ n, (d n).total x r) ≤ E + 33/10^11 + (totalLoss d:ℝ)/B^2) :
    r^2*Blossom.normalized (c d x) r ≤ E - 40596450508190617/10^15 + 138/10^6 := by
  have h0 := budget_cast hf
  have h1 := grad_bound d x hx hr hu
  rw [total_all _ _ _ hd] at he
  rw [add_div] at h0
  rw [neg_div] at h1
  linarith only [h0,h1,he]
end
end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.gate
-- body EarlyJetPrice74Projection

/-! A single 42-bit linear-form price from actual radicals in the
physical chart, after the exact orthogonal change to parity variables. -/
namespace Thomson.EarlyJet.Price74
open Finset
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

def realCoeff (e : Entry) (m : Parity.Map) (i : Fin 4) (j : Fin 19) :=
  ∑ k, Domain.T e i k * Parity.A m k j

theorem radical_map {e : Entry} {m : Parity.Map}
    (hp : KL.valid e) (hm : Parity.Normal m) (i : Fin 4) (j : Fin 19) :
    radical (4*mix e m i j) m.den (dW e i) (nW e i) = 4*realCoeff e m i j := by
  simp only [radical,mix,Link.sum_cast,Int.cast_mul,Int.cast_ofNat,realCoeff,
    Domain.T,scale,Parity.A,mul_sum,sum_mul,sum_div]
  have h1 : 0 < (m.den:ℝ) := by exact_mod_cast hm.1
  have h2 := Real.sqrt_pos.mpr (nW_pos hp i)
  have h3 := Real.sqrt_pos.mpr (dW_pos e i)
  refine sum_congr rfl fun k _ => ?_
  field_simp

theorem coeff_price {e : Entry} {m : Parity.Map} {p : Local}
    (hp : KL.valid e) (hm : Parity.Normal m) (h : Pass e m p) (i : Fin 4) (j : Fin 19) :
    |(p.coeff i j:ℝ)/B - realCoeff e m i j| ≤ 1/B := by
  have h1 : 0 < (m.den:ℝ) := by exact_mod_cast hm.1
  have hb := match_bin h1 (dW_pos e i) (nW_pos hp i) (by norm_num) (h i j)
  have hl : loZ (2*p.coeff i j-1) = p.coeff i j-1 := by unfold loZ;omega
  have hh : hiZ (2*p.coeff i j-1) = p.coeff i j+1 := by unfold hiZ;omega
  rw [bounds,hl,hh,radical_map hp hm] at hb
  norm_num [B,G,offset] at hb ⊢
  exact abs_le.mpr ⟨by linarith only [hb.2],by linarith only [hb.1]⟩

theorem map_eq (e : Entry) (m : Parity.Map) (x : Dir) (r : ℝ) (i : Fin 4) :
    project e (fun j => r*Frame.push (Parity.A m) x j) i =
      r * (∑ j, realCoeff e m i j * x j) := by
  simp only [project,Frame.push,realCoeff,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem maps_close {e : Entry} {m : Parity.Map} {p : Local}
    (hp : KL.valid e) (hm : Parity.Normal m) (h : Pass e m p)
    {x : Dir} (hx : ∀ j, |x j| ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (i : Fin 4) :
    |r*p.y x i-project e (fun j => r*Frame.push (Parity.A m) x j) i| ≤ 19/B := by
  rw [map_eq,← mul_sub,abs_mul,abs_of_nonneg hr]
  apply (mul_le_of_le_one_left (abs_nonneg _) hu).trans
  rw [Local.y,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin 19, 1/(B:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx _)).trans (coeff_price hp hm h i j)
    _ = 19/(B:ℝ) := by simp; ring

theorem xs {x : Dir} (hx : lengthSq x = 1) (j : Fin 19) : |x j| ≤ 1 := by
  have h := single_le_sum (f:=fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  change _ ≤ lengthSq x at h
  exact abs_le.mpr ⟨by nlinarith only [h,hx],by nlinarith only [h,hx]⟩

theorem image_bound {e : Entry} {v : Dir} (hp : KL.valid e)
    (hv : lengthSq v = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (i : Fin 4) : |project e (fun j => r*v j) i| ≤ 4/5 := by
  have h := projection_op hp (fun j => r*v j)
  rw [radial_sq hv] at h
  have h' := (single_le_sum (f:=fun i => project e (fun j => r*v j) i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ i)).trans h
  have hr2 : r^2 ≤ (3/4:ℝ)^2 := pow_le_pow_left₀ hr (hu.trans (by norm_num)) _
  exact abs_le.mpr ⟨by nlinarith only [h',hr2],by nlinarith only [h',hr2]⟩

theorem close_unit {e : Entry} {m : Parity.Map} {p : Local}
    (hp : KL.valid e) (hm : Parity.Normal m) (h : Pass e m p)
    {x : Dir} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12) :
    Unit (fun i => r * p.y x i) ∧ Unit (project e (fun j => r*Frame.push (Parity.A m) x j)) := by
  have hb := image_bound hp ((Parity.normpush _ (Parity.orth hm) x).trans hx) hr hu
  refine ⟨fun i => ?_,fun i => (hb i).trans (by norm_num)⟩
  have hd := maps_close hp hm h (xs hx) hr (hu.trans (by norm_num)) i
  have ht := (abs_sub_abs_le_abs_sub _ _).trans hd
  have hc : (19:ℝ)/B ≤ 1/5 := by norm_num [B]
  change |r * p.y x i| ≤ 1
  linarith only [ht,hb i,hc]

end
end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.close_unit
-- body EarlyJetPrice74Rows

/-! A paired traversal connects rational prices to the rounded polynomial
on the original 4D projections. Every source term is used exactly once. -/
namespace Thomson.EarlyJet.Price74
open Finset PackedShell.Stencil
open Thomson.DelaunayHandoff Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

theorem list_price {ts : List Term} {ss : List PackedShell.Stencil.Row}
    (h : align ts ss = true) (hs : ∀ t ∈ ss, deg t ≤ 6 ∧ 0 < t.d)
    {y z : Four} (hy : Unit y) (hz : Unit z) (hd : ∀ i, |y i-z i| ≤ 19/B) :
    (∀t∈ts, t.deg≤6) ∧ (ts.map (fun t => t.eval y)).sum ≤
      (ss.map (summand z)).sum + (((ts.map Term.loss).sum:Int):ℝ)/B^2 := by
  induction ts generalizing ss with
  | nil => cases ss <;> simp_all [align]
  | cons t ts ih =>
    cases ss with
    | nil => simp [align] at h
    | cons s ss =>
      rw [align,Bool.and_eq_true,decide_eq_true_eq] at h
      have hb := hs s (by simp)
      have hi := ih h.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      constructor
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · simpa only [Term.deg,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,deg] using hb.1
        · exact hi.1 u hu
      have h' : t.eval y ≤ summand z s + (t.loss:ℝ)/B^2 := evaluate_le h.1 hb.2 hy hz hd
      simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
      linarith only [hi.2,h']

theorem local_aggregate {n : Fin 55} {m : Parity.Map} {p : Local} {a : Packet}
    (ha : a.test = true) (hm : Parity.Normal m)
    (h : Pass (pick n) m p) (hs : align p.terms (rows a.source) = true)
    {x : Dir} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12) :
    (∀t∈p.terms, t.deg≤6) ∧ p.total x r ≤
      a.localPrice n (Frame.push (Parity.A m) x) r + (p.loss:ℝ)/B^2 := by
  have ht := Packet.degrees ha
  have hy := close_unit (valid_pick n) hm h hx hr hu
  have hq := list_price hs (fun t ht' => ⟨(ht t ht').1,(ht t ht').2.1⟩) hy.1 hy.2
    (maps_close (valid_pick n) hm h (xs hx) hr (hu.trans (by norm_num)))
  refine ⟨hq.1,hq.2.trans (add_le_add ?_ (le_refl _))⟩
  unfold Packet.localPrice Packet.price
  exact le_add_of_nonneg_right (by positivity)

theorem transfer_data {m : Parity.Map} {a : Fin 55 → Packet} {d : Fin 55 → Local}
    (ha : ∀ n, (a n).test = true) (hm : Parity.Normal m)
    (hp : ∀ n, Pass (pick n) m (d n)) (hs : ∀ n, align (d n).terms (rows (a n).source) = true)
    (hf : Fees d)
    {x : Dir} (hx : lengthSq x = 1) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 740000000002/10^12)
    (hc : Cap (N11Shell.shellChart r (Frame.push (Parity.A m) x)) (5668513/10000000))
    (hl : ∀ n, (a n).localPrice n (Frame.push (Parity.A m) x) r ≤
      term n (Frame.push (Parity.A m) x) r) :
    r^2*Blossom.normalized (c d x) r ≤
      energy (N11Shell.shellChart r (Frame.push (Parity.A m) x)) - comparisonU + 138/10^6 := by
  have hv := (Parity.normpush _ (Parity.orth hm) x).trans hx
  have h (n) := local_aggregate (ha n) hm (hp n) (hs n) hx hr hu
  refine gate hf (fun n => (h n).1) (xs hx) hr (hu.trans (by norm_num)) ?_
  refine (sum_le_sum (s:=univ) fun n _ => (h n).2).trans ?_
  rw [sum_add_distrib,←sum_div,totalLoss,sum_castZ]
  refine add_le_add ?_ (le_refl _)
  refine price_transfer hv hr (hu.trans (by norm_num)) hc ?_
  intro n
  simpa only [term,radial_pair (valid_pick n)] using hl n

end
end Thomson.EarlyJet.Price74
#print axioms Thomson.EarlyJet.Price74.transfer_data
