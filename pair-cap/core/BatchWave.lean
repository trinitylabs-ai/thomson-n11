import BatchHarmonicWeights
import HarmonicUV

-- HarmonicUVSound

namespace Thomson.Radix.Fan
open Finset Thomson.Solid.Jet
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

def uv (z : Six) : UV → ℝ
  | [] => 0
  | (i,j,n)::xs => (n:ℝ) * z.u^i * z.v^j + uv z xs
theorem append (z : Six) (x y : UV) :
    uv z (x++y) = uv z x + uv z y := by
  induction x with
  | nil => simp [uv]
  | cons a t h =>
    obtain ⟨i,j,n⟩ := a
    simp only [List.cons_append,uv,h,add_assoc]

theorem add_apply (z : Six) (d : ℕ) (x y : UV) :
    uv z (add d x y) = uv z x + uv z y := by
  induction d generalizing x y with
  | zero => exact append z x y
  | succ n ih =>
    cases x with
    | nil => simp [add,uv]
    | cons a t =>
      obtain ⟨i,j,s⟩ := a
      cases y with
      | nil => simp [add,uv]
      | cons b r =>
        obtain ⟨k,l,h⟩ := b
        rw [add]
        split_ifs with ha hb
        · simp only [uv,ih]; ring
        · simp only [uv,ih]; ring
        · have h1 : i=k := by omega
          have h2 : j=l := by omega
          subst k l
          rw [uv,ih,uv,uv,Int.cast_add]
          ring

theorem translate_eval (z : Six) (a b : ℕ) (c : ℤ) (v : UV) :
    uv z (translate a b c v) = (c:ℝ)*z.u^a*z.v^b*uv z v := by
  induction v with
  | nil => simp [translate,uv]
  | cons x t ih =>
    obtain ⟨i,j,m⟩ := x
    simp only [translate,List.map_cons,uv,Int.cast_mul,pow_add] at ih ⊢
    rw [ih]
    ring

def layer (z : Six) (A : Frame) : Grid := fun i j => uv z (A i j)
theorem raised (z : Six) (A : Frame) :
    layer z (heightY (heightX A)) = moveY z.v (moveX z.u (layer z A)) := by
  have hx (i j : ℕ) : uv z (heightX A i j) = moveX z.u (layer z A) i j := by
    simp only [heightX,blend,add_apply,translate_eval,moveX,layer,pow_one,pow_zero,mul_one,Int.cast_ofNat]
  ext i j
  simp only [layer,heightY,blend,add_apply,translate_eval,moveY,hx,pow_one,pow_zero,
    mul_one,Int.cast_ofNat]

theorem run_rep (z : Six) (A : Frame) (g : Grid)
    (h : ∀ i ≤ 16, ∀ j ≤ 16, layer z A i j = moment g i j)
    (k i j : ℕ) (hi : i + 2*k ≤ 16) (hj : j+2*k ≤ 16) :
    layer z (run A k) i j = moment (walk z g k) i j := by
  induction k generalizing i j with
  | zero => exact h i (by omega) j (by omega)
  | succ n ih =>
    rw [run,walk,raised,shiftMoment]
    unfold moveX moveY
    simp (disch := omega) only [ih]

theorem uv_fit (z : Six) (i j : ℕ) (c : ℤ) :
    uv z (sparse i j c) = (c:ℝ)*z.u^i*z.v^j := by
  unfold sparse
  split <;> simp_all [uv]

theorem mapped (z : Six) (f : ℕ → UV) (d : ℕ) :
    uv z ((List.range d).flatMap f) = ∑ i ∈ range d, uv z (f i) := by
  induction d with
  | zero => simp [uv]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,append,ih,sum_range_succ]
    simp
theorem fill_eq (z : Six) (q : ℕ) (M : ℕ → ℕ → ℤ) (i j : ℕ) :
    uv z (fill q M i j) =
      ∑ k ∈ range q, ∑ r ∈ range q, (M (i*q+k) (j*q+r):ℝ)*z.u^k*z.v^r := by
  simp only [fill,mapped,uv_fit]

theorem cut (d q : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (d*q), f i = ∑ a ∈ range d, ∑ b ∈ range q, f (a*q+b) := by
  induction d with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem sum_ite_irrel_zero {p : Prop} [Decidable p] {s : Finset ℕ} {f : ℕ → ℝ} :
    (∑ i ∈ s, if p then f i else 0) = if p then ∑ i ∈ s, f i else 0 := by by_cases h : p <;> simp [h]

theorem seed_eval (z : Six) (d q : ℕ) (hq : 0 < q) (M : ℕ → ℕ → ℤ) (i j : ℕ) :
    layer z (seed d q M) i j =
      rowMoment (d*q) (· / q) (· % q) (fun x y => M x y) z i j := by
  have key (a b : ℕ) (hb : b < q) : (a*q+b)/q = a ∧ (a*q+b)%q = b := by
    rw [Nat.mul_comm a q,Nat.mul_add_div hq,Nat.div_eq_of_lt hb,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
    simp
  have hrow (x : ℕ) (v : ℝ) :
      (∑ y ∈ range (d*q), (M x y:ℝ) * (v*(if j = y/q then z.v^(y%q) else 0))) =
       if j < d then ∑ r ∈ range q, (M x (j*q+r):ℝ)*v*z.v^r else 0 := by
    rw [cut]
    have e (a : ℕ) :
        (∑ b ∈ range q, (M x (a*q+b):ℝ) *
          (v*(if j = (a*q+b)/q then z.v^((a*q+b)%q) else 0))) =
        if j=a then ∑ b ∈ range q, (M x (a*q+b):ℝ)*v*z.v^b else 0 := by
      rw [← sum_ite_irrel_zero]
      exact sum_congr rfl fun b hb => by
        rw [(key a b (mem_range.mp hb)).1,(key a b (mem_range.mp hb)).2]
        split <;> ring
    simp only [e,sum_ite_eq,mem_range]
  unfold rowMoment
  simp_rw [hrow]
  by_cases hj : j < d
  · simp only [if_pos hj]
    rw [cut,layer,seed]
    simp only [and_iff_left hj]
    have e (a : ℕ) :
        (∑ b ∈ range q, ∑ r ∈ range q, (M (a*q+b) (j*q+r):ℝ) *
          (if i=(a*q+b)/q then z.u^((a*q+b)%q) else 0)*z.v^r) =
         if i=a then uv z (fill q M a j) else 0 := by
      rw [fill_eq,← sum_ite_irrel_zero]
      exact sum_congr rfl fun b hb => by
        rw [(key a b (mem_range.mp hb)).1,(key a b (mem_range.mp hb)).2]
        split <;> simp
    simp only [e,sum_ite_eq,mem_range]
    split <;> simp [uv]
  · simp [hj,layer,seed,uv]
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.seed_eval

-- HarmonicInput
namespace Thomson.Radix.Fan
open Thomson.Solid Thomson.Solid.Jet Finset Panel
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

theorem Input.complete {t : Input} (h : t.valid) : t.A.Complete 0 t.G := by
  have hp : t.A.Complete (0 + t.G.length) [] := by
    rw [Nat.zero_add,h.2.2.2.2.2.2]
    exact .nil
  simpa only [List.append_nil] using Basis.Complete.append h.2.2.2.2.2.1 hp

def Input.feat (t : Input) : ℕ → Feature := fun x => atom (x/t.q) (x%t.q)
def Input.grid (t : Input) (z : Six) :=
  weight t.feat (fun i j => t.A.raw t.G i j) t.A.n z

theorem first {t : Input} (ht : t.valid) (z : Six) (i : ℕ) (hi : i ≤ 16) (j : ℕ) (hj : j ≤ 16) :
    layer z t.initial i j = moment (t.grid z) i j := by
  have hlt (x : ℕ) (hx : x < t.A.n) : x / t.q ≤ 16 := by
    have hm := (Nat.div_lt_iff_lt_mul ht.2.1).mpr (hx.trans_eq ht.2.2.2.1)
    exact Nat.le_of_lt_succ (hm.trans_le ht.2.2.1)
  unfold Input.initial Input.grid Input.feat
  rw [seed_eval _ _ _ ht.2.1,
    firstMoment t.A.n (· / t.q) (· % t.q) (fun x y => t.A.raw t.G x y) z hlt hi hj,
    ht.2.2.2.1]

theorem spread_congr (z : Six) {m : ℕ} {f g : Grid}
    (h : ∀ i ≤ m, ∀ j ≤ m, f i j = g i j) :
    spread z m f = spread z m g := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  rw [h a (by omega) (b+c) (by omega)]

theorem partial_congr (z : Six) (o : Bool) {m : ℕ} {f g : Grid}
    (h : ∀ i ≤ m, ∀ j ≤ m, f i j = g i j) :
    partialPrice o z m f = partialPrice o z m g := by
  unfold partialPrice
  split
  · by_cases hm : m < 2
    · have ht : m=0 ∨ m=1 := by omega
      have e : spread z (m-1) f = spread z (m-1) g :=
        spread_congr z (fun i hi j hj => h i (by omega) j (by omega))
      rw [e]
      rcases ht with rfl|rfl <;> simp
    · unfold ddSpread
      congr 1
      · congr 1
        exact spread_congr z (fun i hi j hj => h i (by omega) j (by omega))
      · congr 1
        have h0 : spread z (m-2) f = spread z (m-2) g :=
          spread_congr z (fun i hi j hj => h i (by omega) j (by omega))
        have h1 : spread z (m-2) (fun i j => f i (j+1)) = spread z (m-2) (fun i j => g i (j+1)) :=
          spread_congr z (fun i hi j hj => h i (by omega) (j+1) (by omega))
        have h2 : spread z (m-2) (fun i j => f (i+1) j) = spread z (m-2) (fun i j => g (i+1) j) :=
          spread_congr z (fun i hi j hj => h (i+1) (by omega) j (by omega))
        have h3 : spread z (m-2) (fun i j => f (i+1) (j+1)) = spread z (m-2) (fun i j => g (i+1) (j+1)) :=
          spread_congr z (fun i hi j hj => h (i+1) (by omega) (j+1) (by omega))
        rw [h0,h1,h2,h3]
  · exact spread_congr z h

def Input.runVal (t : Input) (z : Six) := ∑ k ∈ range (t.l/2 + 1),
  signK k * coeffMag t.l k *
  partialPrice t.odd z (t.l-2*k) (layer z (run t.initial k))

theorem from_input {p : Configuration 11} (hs : OnUnitSphere p) {t : Input} (h : t.valid) :
    0 ≤ physical p t.runVal := by
  refine (weights_pos hs t.odd h.1 t.feat h.2.2.2.2.1 (Input.complete h)).trans_eq ?_
  apply congrArg (physical p)
  funext z
  change act (t.grid z) (z.op t.odd t.l) = t.runVal z
  rw [evalChart,Input.runVal]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have hl := h.1
  apply congrArg (fun s : ℝ => signK k * coeffMag t.l k * s)
  symm
  exact partial_congr z _ fun i hi j hj => run_rep z _ _ (first h z) k i j (by omega) (by omega)
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.from_input
