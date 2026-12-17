import ShellPhysicalKLSeal

/-! The rank-two orthogonal tangent formula specialized to the actual
four-vector, including both zero-speed endpoint cases. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

theorem vector_unit {x f b : Fin 3 → ℝ}
    (hf : ∑ k, f k ^ 2 = 1) (hbf : dot b f = 0) (hb : dot b x = 0) :
    ∃ e : Fin 3 → ℝ, (∑ k, e k ^ 2) = 1 ∧ dot b e = 0 ∧ (∀ k, x k = speed x * e k) := by
  by_cases h : speed x = 0
  · refine ⟨f,hf,hbf,fun k => ?_⟩
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    rw [← speed_sq,h] at hh
    rw [h,zero_mul]
    nlinarith only [hh]
  refine ⟨fun k => x k / speed x,?_,?_,fun k => (mul_div_cancel₀ _ h).symm⟩
  · simp only [div_pow,← Finset.sum_div,← speed_sq,div_self (pow_ne_zero 2 h)]
  · simp only [dot,← mul_div_assoc,← Finset.sum_div]
    exact (congrArg (fun v => v / speed x) hb).trans (zero_div _)

theorem exp_rot {x e : Fin 3 → ℝ} (hx : ∀ k, x k = speed x*e k) (b : Fin 3 → ℝ) :
    PairDot.rot b e (speed x * 1) = expRow b x := by
  ext k
  rw [PairDot.rot,mul_one,← angle_sinc,expRow]
  rw [hx k]
  ring

def normL (y : Fin 4 → ℝ) := y 0 ^ 2 + y 1 ^ 2
def normR (y : Fin 4 → ℝ) := y 2 ^ 2 + y 3 ^ 2
def deriv (p : Entry) (y : Fin 4 → ℝ) (k : ℕ) :=
  (PairDot.coef (normL y) (normR y) (cosine p) (sine p*y 0) (sine p*y 2)
    (y 1*y 3 - cosine p*y 0*y 2) k).1

def A : Fin 3 → ℝ := ![1,0,0]
def B (p : Entry) : Fin 3 → ℝ := ![cosine p,sine p,0]
def X (y : Fin 4 → ℝ) : Fin 3 → ℝ := ![0,y 0,y 1]
def Y (p : Entry) (y : Fin 4 → ℝ) : Fin 3 → ℝ := ![sine p*y 2,-(cosine p*y 2),y 3]
def Z : Fin 3 → ℝ := ![0,0,1]

theorem coframe {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ) :
    speed (X y)^2 = normL y ∧ speed (Y p y)^2 = normR y ∧
    dot A (B p) = cosine p ∧ dot (X y) (B p) = sine p*y 0 ∧
    dot A (Y p y) = sine p*y 2 ∧
    dot (X y) (Y p y) = y 1*y 3 - cosine p*y 0*y 2 := by
  rw [speed_sq,speed_sq]
  norm_num [normL,normR,X,Y,A,B,Fin.sum_univ_three,Matrix.cons_val_two,dot]
  repeat' apply And.intro
  all_goals first | (linear_combination y 2 ^ 2 * sine_sq hp) | ring

theorem speed_as {x : Fin 3 → ℝ} {t : ℝ} (h : speed x ^ 2 = t) :
    speed x = Real.sqrt t := by
  rw [← h,Real.sqrt_sq (show 0 ≤ speed x from Real.sqrt_nonneg _)]

theorem coord_dot {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ) :
    dot (expRow A (X y)) (expRow (B p) (Y p y)) = pairDot p y := by
  obtain ⟨hs,ht,hc,hx,hy,hxy⟩ := coframe hp y
  rw [dot_exp,dot_comm (B p),hc,hx,hy,hxy,speed_as hs,speed_as ht]
  simp only [normL,normR,pairDot]
  ring

theorem taylor {p : Entry} (hp : KL.valid p) (y : Fin 4 → ℝ) (n : ℕ) :
    |pairDot p y - PairDot.T (deriv p y) n 1| ≤
      (Real.sqrt (normL y) + Real.sqrt (normR y)) ^ n / (n.factorial : ℝ) := by
  have hA : ∑ k, A k ^ 2 = 1 := by norm_num [A,Fin.sum_univ_three,Matrix.cons_val_two]
  have hB : ∑ k, B p k ^ 2 = 1 := by
    norm_num [B,Fin.sum_univ_three,Matrix.cons_val_two]
    linarith only [sine_sq hp]
  have hZ : ∑ k, Z k ^ 2 = 1 := by norm_num [Z,Fin.sum_univ_three,Matrix.cons_val_two]
  obtain ⟨e,he,hae,hx⟩ := vector_unit hZ (b:=A) (x:=X y)
    (by norm_num [A,Z,dot,Fin.sum_univ_three,Matrix.cons_val_two]) (by norm_num [A,X,dot,Fin.sum_univ_three,Matrix.cons_val_two])
  obtain ⟨f,hf,hbf,hy⟩ := vector_unit hZ (b:=B p) (x:=Y p y)
    (by norm_num [B,Z,dot,Fin.sum_univ_three,Matrix.cons_val_two]) (by simp [B,Y,dot,Fin.sum_univ_three,Matrix.cons_val_two];ring)
  obtain ⟨hs,ht,hc,h1,h2,h3⟩ := coframe hp y
  have hl : speed (X y) * dot e (B p) = sine p*y 0 := by
    refine Eq.trans ?_ h1
    rw [dot,Finset.mul_sum,dot]
    exact Finset.sum_congr rfl fun k _ => by rw [hx k,mul_assoc]
  have hr : speed (Y p y) * dot A f = sine p*y 2 := by
    refine Eq.trans ?_ h2
    rw [dot,Finset.mul_sum,dot]
    exact Finset.sum_congr rfl fun k _ => by rw [hy k];ring
  have hm : speed (X y)*speed (Y p y)*dot e f = y 1*y 3 - cosine p*y 0*y 2 := by
    refine Eq.trans ?_ h3
    rw [dot,Finset.mul_sum,dot]
    exact Finset.sum_congr rfl fun k _ => by rw [hx k,hy k];ring
  have hh := PairDot.pair_dot_taylor hA he hae hB hf hbf
    (show 0 ≤ speed (X y) from Real.sqrt_nonneg _)
    (show 0 ≤ speed (Y p y) from Real.sqrt_nonneg _) n (show (0:ℝ) ≤ 1 by norm_num)
  rw [exp_rot hx,exp_rot hy,coord_dot hp,hs,ht,hc,hl,hr,hm,mul_one,speed_as hs,speed_as ht] at hh
  exact hh

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.taylor

/-! Uniform eighth-degree dot minorant and the guard/4 price. These are
valid for all nonnegative horizons H, including H=0. -/
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Frame33 Frame33.KL Transfer BridgeMove
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

def localNorm (y : Fin 4 → ℝ) := ∑ a, y a ^ 2

theorem speed_pair (y : Fin 4 → ℝ) :
    (Real.sqrt (normL y) + Real.sqrt (normR y)) ^ 2 ≤ 2 * localNorm y := by
  have hl := Real.sq_sqrt (show 0 ≤ normL y from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr := Real.sq_sqrt (show 0 ≤ normR y from add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [show localNorm y = normL y + normR y by
        rw [localNorm,Fin.sum_univ_four,normL,normR];ring]
  linarith only [hl,hr,sq_nonneg (Real.sqrt (normL y) - Real.sqrt (normR y))]

theorem ninth (y : Fin 4 → ℝ) {H : ℝ} (hn : 0 ≤ H) (hy : localNorm y ≤ H^2) :
    (Real.sqrt (normL y) + Real.sqrt (normR y)) ^ 9 ≤
      16 * Real.sqrt 2 * H * localNorm y ^ 4 := by
  let t := Real.sqrt (normL y) + Real.sqrt (normR y)
  have ht : 0 ≤ t := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h : t ≤ Real.sqrt 2 * H := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact (speed_pair y).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have he := mul_le_mul h (pow_le_pow_left₀ (sq_nonneg _) (speed_pair y) 4)
    (pow_nonneg (sq_nonneg _) 4) (ht.trans h)
  change t^9 ≤ _
  change t * (t^2)^4 ≤ _ at he
  linarith only [he]

def dotMinorant (p : Entry) (H : ℝ) (y : Fin 4 → ℝ) :=
  PairDot.T (deriv p y) 9 1 - (16 * Real.sqrt 2 * H / 362880) * localNorm y ^ 4

theorem dotMinorant_le {p : Entry} (hp : KL.valid p) {y : Fin 4 → ℝ} {H : ℝ}
    (hn : 0 ≤ H) (hy : localNorm y ≤ H^2) : dotMinorant p H y ≤ pairDot p y := by
  have h := (abs_le.mp (taylor hp y 9)).1
  rw [show Nat.factorial 9 = 362880 by decide +kernel,Nat.cast_ofNat] at h
  unfold dotMinorant
  linarith only [h,ninth y hn hy]

theorem fee_guard {q t d a : ℝ} (hl : -1 ≤ t) (ht : t < 1) (hd : d ≤ t)
    (ha : 0 ≤ a) (hh : a ≤ 1) (h : a ≤ 1 - 2*(1-d)*q^2) :
    q + a/4 ≤ Native.cost t := by
  have hq : (2 - 2*t)*q^2 ≤ 1 - a := by
    linarith only [h,mul_le_mul_of_nonneg_right hd (sq_nonneg q)]
  have hn : 0 < 2 - 2*t := by linarith only [ht]
  let v := Native.cost t
  have hv : 1/2 ≤ v := by
    have hw : Real.sqrt (2 - 2*t) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> linarith only [hl]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) hw
  have he : (2 - 2*t)*v^2 = 1 := by
    rw [show v = 1 / Real.sqrt (2-2*t) by rfl,div_pow,one_pow,
      Real.sq_sqrt hn.le,mul_one_div_cancel hn.ne']
  have hb : q ≤ (1-a/2)*v := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith only [hh]) (by linarith only [hv]))
    apply le_of_mul_le_mul_left _ hn
    rw [mul_pow,mul_left_comm,he,mul_one]
    linarith only [hq,sq_nonneg a]
  change q + a/4 ≤ v
  linarith only [hb,mul_le_mul_of_nonneg_left hv ha]

theorem pay {p : Entry} (hp : KL.valid p) {y : Fin 4 → ℝ} {H a q : ℝ}
    (hn : 0 ≤ H) (hy : localNorm y ≤ H^2) (ha : 0 ≤ a) (hh : a ≤ 1)
    (hc : pairDot p y ≤ 566898/1000000)
    (h : a ≤ 1 - 2*(1-dotMinorant p H y)*q^2) :
    q + a/4 ≤ Native.cost (pairDot p y) := by
  have hl : -1 ≤ pairDot p y := by
    let v := complete p y
    have h0 := dot_bounds (Archive.chart_unit 1 v p.i) (Archive.chart_unit 1 v p.j)
    rw [pair_equation hp,show project p v = y from project_complete hp y] at h0
    exact h0.1
  exact fee_guard hl (by linarith only [hc]) (dotMinorant_le hp hn hy) ha hh h

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.dotMinorant_le
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.pay
