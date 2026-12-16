import PairModelPeel
import BatchPairTests
import BatchPairIdeal

-- Begin PairModelSieveSound.lean

/-! A deterministic certificate of a six-variable identity via three
cyclic projections. The first bound rules out carries even after
aliasing, the strict rank descent rules out every alias. -/

namespace Thomson.Radix.Sieve
open Ideal Finset
noncomputable section
set_option maxHeartbeats 1300000

abbrev Poly := List (Powers × ℤ)
def proj (p : Plane) (v : Poly) : Vec := v.map fun t => (address p t.1,t.2)
def amount : Poly → ℕ
  | [] => 0
  | (_,a)::v => a.natAbs + amount v
def evaluate (x : Powers → ℝ) : Poly → ℝ
  | [] => 0
  | (t,a)::v => a * x t + evaluate x v
def single (x y : Powers) : ℝ := if x=y then 1 else 0
def span (v : Poly) := (v.map Prod.fst).toFinset
def raw (p : Plane) (b : ℕ) : Poly → ℤ
  | [] => 0
  | (x,k)::v => k * (b:ℤ)^(lin p x) + raw p b v
def modulus (p : Plane) (b : ℕ) : ℤ := (b:ℤ)^p.q-1

theorem span_mem (y : Powers) (v : Poly) (hy : y ∈ span v) :
    ∃ k, (y,k) ∈ v := by
  simpa [span] using hy

theorem evaluate_eq_sum (g : Powers → ℝ) (v : Poly) (s : Finset Powers)
    (hs : span v ⊆ s) :
    evaluate g v = ∑ x ∈ s, g x * evaluate (single x) v := by
  induction v with
  | nil => simp [evaluate]
  | cons t v ih =>
    obtain ⟨y,k⟩ := t
    have hy : y ∈ s := hs (by simp [span])
    have ht : span v ⊆ s := fun x hx => hs (by simpa [span] using
      (show x=y ∨ x ∈ span v from Or.inr hx))
    simp only [evaluate,mul_add,sum_add_distrib,ih ht,single]
    simp [hy,mul_comm]

theorem projected (p : Plane) (v : Poly) (x : ℕ → ℝ) :
    value x (proj p v) = evaluate (fun y => x (address p y)) v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨y,k⟩ := t
    simp only [proj,List.map_cons,value,evaluate] at ih ⊢
    rw [ih]

theorem cyclic (p : Plane) (b t : ℕ) :
    (b:ℤ)^t ≡ (b:ℤ)^(t%p.q) [ZMOD modulus p b] := by
  have hc : (b:ℤ)^p.q ≡ 1 [ZMOD modulus p b] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,modulus]
  have hh := (hc.pow (t/p.q)).mul_left ((b:ℤ)^(t%p.q))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at hh
  exact hh

theorem code_eq (p : Plane) (b : ℕ) (v : Poly) :
    raw p b v ≡ code b (proj p v) [ZMOD modulus p b] := by
  induction v with
  | nil => exact Int.ModEq.refl _
  | cons t v ih =>
    obtain ⟨x,c⟩ := t
    simp only [proj,List.map_cons,code,raw,address,Nat.cast_pow] at ih ⊢
    exact ((cyclic p b (lin p x)).mul_left c).add ih

theorem proj_mass (p : Plane) (v : Poly) :
    mass (proj p v) = amount v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨x,c⟩ := t
    simp only [proj,List.map_cons,mass,amount] at ih ⊢
    rw [ih]

theorem code_norm (p : Plane) (b : ℕ) (v : Poly)
    (hb : 1 ≤ b) (hq : 0 < p.q) :
    (code b (proj p v)).natAbs ≤ amount v * b^(p.q-1) := by
  induction v with
  | nil => simp [proj,code,amount]
  | cons t v ih =>
    obtain ⟨x,c⟩ := t
    simp only [proj,List.map_cons,code,amount,Nat.add_mul] at ih ⊢
    refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by
      have ha := Nat.mod_lt (lin p x) hq
      unfold address; omega))

theorem proj_zero (p : Plane) (b : ℕ) (v : Poly)
    (hq : 0 < p.q) (hb : amount v + 1 < b)
    (hc : raw p b v ≡ 0 [ZMOD modulus p b]) :
    ∀ x : ℕ → ℝ, evaluate (fun y => x (address p y)) v = 0 := by
  have ht : b^(p.q-1)*b = b^p.q := by rw [← pow_succ,Nat.sub_add_cancel hq]
  have hu : amount v * b^(p.q - 1) + 1 < b^p.q := by
    have hv : 1 ≤ b^(p.q-1) := Nat.one_le_pow _ _ (by omega)
    rw [← ht, Nat.mul_comm _ b]
    exact lt_of_le_of_lt (Nat.add_le_add_left hv _) (by
      rw [← Nat.succ_mul]; exact Nat.mul_lt_mul_of_pos_right hb hv)
  have hm : amount v * b^(p.q-1) < (modulus p b).natAbs := by
    rw [modulus,← Int.natCast_pow];omega
  have he := (code_eq p b v).symm.trans hc
  have hz : code b (proj p v) = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_zero_iff_dvd.mp he)
      (lt_of_le_of_lt (code_norm p b v (by omega) hq) hm)
  have hy : certificate b (proj p v) [] := by
    rw [certificate,proj_mass,mass,code]; exact ⟨by omega,hz⟩
  intro x
  rw [← projected p v x,sound hy,value]

theorem peel {h : Atlas} (hs : approved h = true)
    (v : Poly) (hd : ∀ t ∈ v, deg t.1 ≤ 16)
    (hz : ∀ p, Member h p → ∀ g : ℕ → ℝ, evaluate (fun x => g (address p x)) v = 0)
    (g : Powers → ℝ) : evaluate g v = 0 := by
  have hg : ∀ y ∈ span v, deg y ≤ 16 := by
    intro y hy
    obtain ⟨k,hk⟩ := span_mem y v hy
    exact hd (y,k) hk
  have hk : ∀ n : ℕ, ∀ x ∈ span v, rank h x < n → evaluate (single x) v = 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ hf => False.elim (Nat.not_lt_zero _ hf)
    | succ n ih =>
      intro x hx hn
      obtain ⟨p,hp,hx'⟩ := minimum h x
      have he := hz p hp (fun i => if i=address p x then 1 else 0)
      rw [evaluate_eq_sum _ v (span v) (by rfl)] at he
      rw [sum_eq_single_of_mem x hx] at he
      · simpa using he
      · intro y hy hne
        by_cases hsame : address p y = address p x
        · have hr := strictly_lower hs (hg x hx) hp hx' (hg y hy) hsame hne
          rw [ih y hy (by omega),mul_zero]
        · simp [hsame]
  rw [evaluate_eq_sum g v (span v) (by rfl)]
  exact sum_eq_zero fun x hx => by rw [hk (rank h x+1) x hx (by omega),mul_zero]

end
end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.peel

-- Begin PairModelSieveAlgebra.lean

namespace Thomson.Radix.Sieve
open Ideal
noncomputable section
set_option maxHeartbeats 1500000

def tx (y : Powers) (c : ℤ) (v : Poly) := v.map fun (x,k) => (times y x, c*k)
def mul : Poly → Poly → Poly
  | [],_ => []
  | (y,c)::u,v => tx y c v ++ mul u v

def under (n : ℕ) (u : Poly) : Prop := ∀ t ∈ u, deg t.1 ≤ n
theorem split_bound {u : Poly} {n : ℕ} {x : Powers} {k : ℤ}
    (h : under n ((x,k)::u)) : deg x ≤ n ∧ under n u :=
  ⟨h (x,k) (List.mem_cons_self), fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
theorem under_add {u v : Poly} {n : ℕ} (hu : under n u) (hv : under n v) :
    under n (u++v) := by
  exact fun t ht => (List.mem_append.mp ht).elim (hu t) (hv t)
theorem deg_mul (x y : Powers) : deg (times x y) = deg x + deg y := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  obtain ⟨i,j,k,l,s,t⟩ := y
  simp only [deg,times]; omega
theorem under_mul {u v : Poly} {m n : ℕ} (hu : under m u) (hv : under n v) :
    under (m+n) (mul u v) := by
  induction u with
  | nil => simp [mul,under]
  | cons a u ih =>
    obtain ⟨x,c⟩ := a
    obtain ⟨hx,ht⟩ := split_bound hu
    rw [mul]
    refine under_add ?_ (ih ht)
    intro s hs
    obtain ⟨⟨y,k⟩,hy,rfl⟩ := List.mem_map.mp hs
    change deg (times x y) ≤ m+n
    rw [deg_mul]
    exact Nat.add_le_add hx (hv (y,k) hy)
theorem amount_add (u v : Poly) : amount (u++v) = amount u + amount v := by
  induction u with
  | nil => simp [amount]
  | cons a u ih => obtain ⟨x,c⟩ := a; simp only [List.cons_append,amount,ih,add_assoc]
theorem amount_tx (y : Powers) (c : ℤ) (v : Poly) :
    amount (tx y c v) = c.natAbs * amount v := by
  unfold tx
  induction v with
  | nil => simp [amount]
  | cons a v ih =>
    obtain ⟨x,k⟩ := a
    simp only [List.map_cons,amount,Int.natAbs_mul,ih,Nat.mul_add]
theorem amount_mul (u v : Poly) : amount (mul u v) = amount u * amount v := by
  induction u with
  | nil => simp [amount,mul]
  | cons a u ih =>
    obtain ⟨x,k⟩ := a
    rw [mul,amount_add,amount_tx,ih,amount,Nat.add_mul]
theorem eval_add (u v : Poly) (g : Powers → ℝ) :
    evaluate g (u++v) = evaluate g u + evaluate g v := by
  induction u with
  | nil => simp [evaluate]
  | cons a u ih => obtain ⟨x,c⟩ := a; simp only [List.cons_append,evaluate,ih,add_assoc]
theorem eval_tx (y : Powers) (c : ℤ) (v : Poly) (g : Powers → ℝ)
    (hg : ∀ x y, g (times x y) = g x * g y) :
    evaluate g (tx y c v) = c * g y * evaluate g v := by
  unfold tx
  induction v with
  | nil => simp [evaluate]
  | cons a v ih =>
    obtain ⟨x,k⟩ := a
    simp only [List.map_cons,evaluate,ih,hg,Int.cast_mul]
    ring
theorem eval_mul (u v : Poly) (g : Powers → ℝ)
    (hg : ∀ x y, g (times x y) = g x * g y) :
    evaluate g (mul u v) = evaluate g u * evaluate g v := by
  induction u with
  | nil => simp [evaluate,mul]
  | cons a u ih =>
    obtain ⟨x,k⟩ := a
    rw [mul,eval_add,eval_tx _ _ _ _ hg,ih,evaluate,add_mul]
theorem linear (p : Plane) (x y : Powers) : lin p (times x y) = lin p x + lin p y := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  obtain ⟨i,j,k,l,s,t⟩ := y
  simp only [times,lin]; ring
theorem raw_add (p : Plane) (b : ℕ) (u v : Poly) :
    raw p b (u++v) = raw p b u + raw p b v := by
  induction u with
  | nil => simp [raw]
  | cons a u ih =>
    obtain ⟨x,k⟩ := a; simp only [List.cons_append,raw,ih,add_assoc]
theorem raw_tx (p : Plane) (b : ℕ) (y : Powers) (c : ℤ) (v : Poly) :
    raw p b (tx y c v) = c * (b:ℤ)^(lin p y) * raw p b v := by
  unfold tx
  induction v with
  | nil => simp [raw]
  | cons a v ih =>
    obtain ⟨x,k⟩ := a
    simp only [List.map_cons,raw,ih,linear,pow_add]
    ring
theorem raw_mul (p : Plane) (b : ℕ) (u v : Poly) : raw p b (mul u v) = raw p b u * raw p b v := by
  induction u with
  | nil => simp [raw,mul]
  | cons a u ih =>
    obtain ⟨x,k⟩ := a
    rw [mul,raw_add,raw_tx,ih,raw,add_mul]

def minus (v : Poly) := tx (0,0,0,0,0,0) (-1) v
theorem recover {h : Atlas} (hs : approved h = true)
    (u v : Poly) (hu : under 16 u) (hv : under 16 v)
    {b : ℕ} (hb : amount u + amount v + 1 < b)
    (hc : ∀ p, Member h p → 0 < p.q ∧ raw p b u ≡ raw p b v [ZMOD modulus p b])
    (r : Angles) :
    evaluate (ev · r) u = evaluate (ev · r) v := by
  let z := u ++ minus v
  have hz : under 16 z := by
    apply under_add hu
    intro t ht
    obtain ⟨⟨x,k⟩,hx,rfl⟩ := List.mem_map.mp ht
    change deg (times (0,0,0,0,0,0) x) ≤ 16
    rw [deg_mul,show deg (0,0,0,0,0,0)=0 from rfl,Nat.zero_add]
    exact hv (x,k) hx
  have hm : amount z + 1 < b := by
    simpa [z,minus,amount_add,amount_tx] using hb
  have he := peel hs z hz (fun p hp => proj_zero p b z (hc p hp).1 hm (by
    rw [show z=u++minus v from rfl,raw_add,minus,raw_tx]
    have hd := (hc p hp).2.sub_right (raw p b v)
    simpa [lin,sub_eq_add_neg] using hd)) (ev · r)
  rw [show z=u++minus v from rfl,eval_add,minus,eval_tx _ _ _ _ (fun x y => ev_mul x y r)] at he
  obtain ⟨a,d,c,i,j,k⟩ := r
  simpa only [ev,pow_zero,mul_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul,
    ← sub_eq_add_neg,sub_eq_zero] using he
end
end Thomson.Radix.Sieve
#print axioms Thomson.Radix.Sieve.recover
