import BatchPairRestMaps
import PairModelFour
import BatchPairIdealDone

-- Begin PairModelRestCases.lean

namespace Thomson.Radix.Rest
open Collection Wire Unseen Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6
noncomputable section
set_option maxHeartbeats 1600000
theorem take6pos {p : Config} {m : ℝ} {e : Edge} (h : Support loose p m e) :
    0 ≤ price (B6.TX p e) remaining6 :=
  pack_nonneg init6.1 wb (by decide +kernel) init6.2 h terms6 take6

theorem rest7 {p : Config} {m : ℝ} {e : Edge} (h : Support w7 p m e) :
    0 ≤ price (tape w7 p e) U7.remaining :=
  pack_nonneg init7.1 validBudget7.1 (by decide +kernel) init7.2 h terms7 take7

theorem free7 {p : Config} {m : ℝ} {e : Edge} (h : Support w7 p m e) :
    0 ≤ price (tape w7 p e) U7.untouched :=
  payout init7.1 validBudget7.1 (by decide +kernel) init7.2 h good7 equals7

theorem rest8 {p : Config} {m : ℝ} {e : Edge} (h : Support w8 p m e) :
    0 ≤ price (tape w8 p e) U8.remaining :=
  pack_nonneg init8.1 validBudget8.1 (by decide +kernel) init8.2 h terms8 take8

theorem free8 {p : Config} {m : ℝ} {e : Edge} (h : Support w8 p m e) :
    0 ≤ price (tape w8 p e) U8.untouched :=
  payout init8.1 validBudget8.1 (by decide +kernel) init8.2 h good8 equals8

theorem rest9 {p : Config} {m : ℝ} {e : Edge} (h : Support w9 p m e) :
    0 ≤ price (tape w9 p e) U9.remaining :=
  pack_nonneg init9.1 validBudget9.1 (by decide +kernel) init9.2 h terms9 take9

theorem free9 {p : Config} {m : ℝ} {e : Edge} (h : Support w9 p m e) :
    0 ≤ price (tape w9 p e) U9.untouched :=
  payout init9.1 validBudget9.1 (by decide +kernel) init9.2 h good9 equals9
end
end Thomson.Radix.Rest
#print axioms Thomson.Radix.Rest.take6pos
#print axioms Thomson.Radix.Rest.rest7
#print axioms Thomson.Radix.Rest.free9

-- Begin PairModelFourSound.lean

/-! Clenshaw's backward recurrence assembles the twelve Fourier blocks
in the monomial basis, including all three repeated-index terms.
The degree-zero step is separate since Q₁(x,y,t) = t-xy. -/
namespace Thomson.Radix.Four
open Finset Collection Mixed Thomson.Sem Thomson.PairModel Thomson.CapHigh
open Thomson.PairEdge (Config)
open Thomson.StarInst (qreal)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6800

def mon (u v t : ℝ) (i : ℕ) : ℝ := u^(i/16%16) * v^(i%16) * t^(i/256)
def coef (k : ℕ) : ℝ := if k = 0 then 1 else 2
def energy (k : ℕ) (a b : Vec) (u v t : ℝ) :=
  let q := qreal u v t k
  q.1 * value (mon u v t) a +
    (q.2 - coef k * (t-u*v) * q.1) * value (mon u v t) b

theorem shifted (u v t : ℝ) (i j k : ℕ) (hi : i ≤ 2) (hj : j ≤ 2)
    (c : ℤ) (x : Vec) (hx : light x = true) :
    value (mon u v t) (shift (16*i+j+256*k) c x) =
      c * (u^i*v^j*t^k) * value (mon u v t) x := by
  induction x with
  | nil => simp [shift,value]
  | cons a x ih =>
    obtain ⟨s,r⟩ := a
    rw [light,List.all_cons,Bool.and_eq_true] at hx
    have hs : s%16 ≤ 13 ∧ s/16%16 ≤ 13 := of_decide_eq_true hx.1
    unfold shift at ih ⊢
    rw [List.map_cons,value,ih hx.2,value]
    simp only [mon,Int.cast_mul,
      show (s+(16*i+j+256*k))/16%16 = s/16%16+i by omega,
      show (s+(16*i+j+256*k))%16 = s%16+j by omega,
      show (s+(16*i+j+256*k))/256 = s/256+k by omega,pow_add]
    ring

theorem eval_q (u v t : ℝ) (k : ℕ) (x : Vec) (hx : light x = true) :
    value (mon u v t) (q k x) = coef k * (t-u*v) * value (mon u v t) x := by
  let c : ℤ := if k=0 then 1 else 2
  change value _ (plus (shift (16*0+0+256*1) c x) (shift (16*1+1+256*0) (-c) x)) = _
  rw [plus,join_eval,shifted _ _ _ 0 0 1 (by decide) (by decide) _ _ hx,
    shifted _ _ _ 1 1 0 (by decide) (by decide) _ _ hx]
  have hc : (c:ℝ) = coef k := by unfold c coef; split <;> norm_num
  rw [Int.cast_neg,hc]
  ring

theorem eval_d (u v t : ℝ) (x : Vec) (hx : light x = true) :
    value (mon u v t) (d x) = -((1-u^2)*(1-v^2)) * value (mon u v t) x := by
  simp only [d,plus,join_eval]
  have s (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) (c : ℤ) :=
    shifted u v t i j 0 hi hj c x hx
  have h0 := s 0 0 (by decide) (by decide) (-1)
  have h1 := s 0 2 (by decide) (by decide) 1
  have h2 := s 2 0 (by decide) (by decide) 1
  have h3 := s 2 2 (by decide) (by decide) (-1)
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Int.cast_neg,Int.cast_one] at h0 h1 h2 h3
  rw [h0,h1,h2,h3]
  ring

theorem raw_eval (u v t : ℝ) {f : Radix.Factor} (hn : f.n ≤ 16) :
    value (mon u v t) (f.cost raw) =
      ∑ i ∈ range f.n, ∑ j ∈ range f.n, (f.cell i j:ℝ) * (u^i*v^j) := by
  rw [Factor.cost,value_sum]
  apply sum_congr rfl
  intro i hi
  rw [value_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  rw [value_scale,raw,value,value,mon,
    show (16*i+j)/16%16=i by omega,show (16*i+j)%16=j by omega,
    show (16*i+j)/256=0 by omega]
  simp

theorem point (u v t : ℝ) {k : ℕ} {x y z : Vec} {f : Radix.Factor}
    (h : step k f x y z) :
    energy k z x u v t =
      (∑ i ∈ range f.n, ∑ j ∈ range f.n,
        (f.cell i j:ℝ) * pole k (fun n a => a^n) i j u v t) + energy (k+1) x y u v t := by
  obtain ⟨_,_,hn,hx,hy,hz⟩ := h
  have en : value (mon u v t) z = value (mon u v t) (f.cost raw) +
      (value (mon u v t) (q k x) + value (mon u v t) (d y)) := by
    rw [← Ideal.agrees_eval hz,plus,join_eval,plus,join_eval]
  simp only [energy,en,raw_eval u v t hn,eval_q u v t k x hx,eval_d u v t y hy,
    qreal,show coef (k+1)=2 by simp [coef],pole,← mul_assoc,← sum_mul]
  ring

theorem linear {p : Config} (hs : OnUnitSphere p) (A B : ℝ → ℝ → ℝ → ℝ) :
    bvEval p (fun u v t => A u v t + B u v t) = bvEval p A + bvEval p B := by
  simp only [bv_normalization hs,byTriple,sum_add_distrib,add_div]

theorem total_value {p : Config} (hs : OnUnitSphere p) (k : ℕ) (f : Radix.Factor) :
    bvEval p (fun u v t => ∑ i ∈ range f.n, ∑ j ∈ range f.n, (f.cell i j:ℝ) *
        pole k (fun n a => a^n) i j u v t) =
        ∑ i ∈ range f.n, ∑ j ∈ range f.n, (f.cell i j:ℝ) * bvEval p (pole k (fun n a => a^n) i j) := by
  simp only [bv_normalization hs,byTriple,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  apply congrArg (fun x : ℝ => x/990)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum]

theorem nonneg {w : Window} {p : Config} {m : ℝ} {e : Edge} (hp : Support w p m e)
    {k : ℕ} {x y : Vec} (h : Built k x y) : 0 ≤ bvEval p (energy k x y) := by
  induction h with
  | zero => simp [bv_normalization hp.unit,byTriple,energy,value]
  | @up n a b f c _ hs ih =>
    have hp1 := Gram.trace_pos (f.gram (Block.fourier n (fun i a => a^i))) hp
    have hh : energy n c a = fun u v t =>
        (∑ i ∈ range f.n, ∑ j ∈ range f.n, (f.cell i j:ℝ) *
          pole n (fun i s => s^i) i j u v t) + energy (n+1) a b u v t :=
      funext fun u => funext fun v => funext fun t => point _ _ _ hs
    rw [hh,linear hp.unit,total_value hp.unit]
    apply add_nonneg _ ih
    refine hp1.trans_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
    rw [Factor.gram_z hs.1 _ (mem_range.mp hi) (mem_range.mp hj),hs.2.1]
    simp only [Nat.cast_one,one_pow,div_one]; rfl

theorem built_eval {w : Window} {p : Config} {m : ℝ} {e : Edge} (hp : Support w p m e)
    {x y : Vec} (h : Built 0 x y) :
    0 ≤ bvEval p (fun u v t => value (mon u v t) x) := by
  have h0 : energy 0 x y = fun u v t => value (mon u v t) x := by
    funext u v t
    simp [energy,coef,qreal]
  rw [← h0]
  exact nonneg hp h

end
end Thomson.Radix.Four
#print axioms Thomson.Radix.Four.built_eval
