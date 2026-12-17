import PrismRoute
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- PrismWords

namespace Thomson.Prism.Route
open Finset
noncomputable section
set_option maxHeartbeats 1600000

abbrev Poly := List (Word × ℤ)
def size : Poly → ℕ
  | [] => 0
  | (_,k)::l => k.natAbs + size l

def atWord {K : Type} [Semiring K] (x : Letter → K) (t : Word) : K :=
  (t.map x).prod

def weigh {K : Type} [Ring K] (g : Word → K) : Poly → K
  | [] => 0
  | (w,c)::t => c * g w + weigh g t

def okay (l : Poly) : Prop := ∀ t ∈ l, t.1.length ≤ 6 ∧ mask t.1
def extend (x : Word) := x ++ List.replicate (6-x.length) (0:Letter)
def canon (x : Word) := (extend x).mergeSort (· ≥ ·)

theorem rearrange (x : Word) : (canon x).Perm (extend x) := List.mergeSort_perm _ _

theorem value_canon {K : Type} [CommSemiring K] (u : Letter → K)
    (hu : u 0=1) (x : Word) : atWord u (canon x) = atWord u x := by
  unfold atWord
  rw [((rearrange x).map u).prod_eq]
  simp [extend,List.map_replicate,hu]

theorem ev_canon {f : ℕ → ℕ} (h : f 0 = 0) (x : Word) :
    ev (canon x) f = ev x f := by
  unfold ev
  rw [((rearrange x).map (fun i => f i.val)).sum_eq]
  simp [extend,List.map_replicate,h]

theorem canon_valid (x : Word) (hl : x.length ≤ 6) (hm : mask x) :
    valid (canon x) := by
  refine ⟨?_,List.pairwise_mergeSort' (· ≥ ·) _,?_⟩
  · rw [(rearrange x).length_eq,extend,List.length_append,List.length_replicate]
    omega
  · rw [mask,ev_canon (show fst 0 = 0 from rfl),ev_canon (show snd 0 = 0 from rfl)]
    exact hm

theorem atWord_bound (x : Letter → ℝ) (h : ∀ j, |x j| ≤ 1) (t : Word) :
    |atWord x t| ≤ 1 := by
  induction t with
  | nil => simp [atWord]
  | cons a t ih =>
    rw [show atWord x (a::t) = x a * atWord x t by simp [atWord],abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans (h a)

def addr (a : Book) (h : 0 < a.q) (i : I) (x : Word) : Fin a.q :=
  ⟨hash a i x,Nat.mod_lt _ h⟩

def counts {n : ℕ} (p : Word → Fin n) : Poly → Fin n → ℤ
  | [],_ => 0
  | (w,c)::v,j => (if p w = j then c else 0) + counts p v j

theorem counts_bound {n : ℕ} (p : Word → Fin n) (l : Poly) (j : Fin n) :
    |counts p l j| ≤ (size l:ℤ) := by
  induction l with
  | nil => simp [counts,size]
  | cons a l ih =>
    obtain ⟨w,c⟩ := a
    rw [counts,size,Nat.cast_add]
    apply le_trans (abs_add_le _ _) (add_le_add ?_ ih)
    split <;> simp

theorem regroup {n : ℕ} (p : Word → Fin n) (l : Poly)
    {K : Type} [CommRing K] (f : Fin n → K) :
    weigh (fun w => f (p w)) l = ∑ j, (counts p l j : K) * f j := by
  induction l with
  | nil => simp [weigh,counts]
  | cons z l ih =>
    obtain ⟨w,c⟩ := z
    simp only [weigh,counts,Int.cast_add,apply_ite (Int.cast (R:=K)),Int.cast_zero,add_mul,sum_add_distrib,ih]
    simp [ite_mul,eq_comm]

theorem congr_weigh {K : Type} [Ring K] {l : Poly} {f g : Word → K}
    (h : ∀ t ∈ l, f t.1 = g t.1) : weigh f l = weigh g l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨w,c⟩ := t
    rw [weigh,weigh,show f w=g w from h (w,c) List.mem_cons_self]
    exact congrArg _ (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem weigh_sum (l : Poly) (f : I → Word → ℝ) :
    weigh (fun w => ∑ i, f i w) l = ∑ i, weigh (f i) l := by
  induction l with
  | nil => simp [weigh]
  | cons a l ih =>
    obtain ⟨w,c⟩ := a
    simp only [weigh,mul_sum,sum_add_distrib,ih]

def scalar (a : Book) (i : I) (b : ℤ) (j : Letter) : ℤ := b^(a.w i j.val)
theorem weight_mono (a : Book) (i : I) (b : ℤ) (w : Word) :
    atWord (scalar a i b) w = b^(ev w (a.w i)) := by
  induction w with
  | nil => simp [ev,atWord]
  | cons j t ih =>
    simp only [ev,atWord,List.map_cons,List.sum_cons,List.prod_cons] at ih ⊢
    rw [ih,pow_add]
    rfl

theorem reduce_code (a : Book) (h : 0 < a.q) (i : I) (b : ℤ) (v : Poly) :
    weigh (atWord (scalar a i b)) v ≡
      weigh (fun w => b^(addr a h i w).val) v [ZMOD b^a.q-1] := by
  induction v with
  | nil => exact Int.ModEq.refl _
  | cons t v ih =>
    obtain ⟨w,c⟩ := t
    have hb : b^a.q ≡ 1 [ZMOD b^a.q-1] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
    let k := ev w (a.w i)
    have he := (hb.pow (k/a.q)).mul_left (b^(k%a.q))
    rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at he
    rw [weigh,weigh,weight_mono]
    exact (he.mul_left c).add ih

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.reduce_code

-- PrismAlgebra
/-! Sparse symbolic arithmetic specified by scalar evaluation in any
commutative ring. No expanded sextic is used as an input to the kernel. -/
namespace Thomson.Prism.Route
open Finset
noncomputable section
set_option maxHeartbeats 1350000

def evl {K : Type} [CommRing K] (x : Letter → K) (l : Poly) := weigh (atWord x) l
def times (w : Word) (k : ℤ) (l : Poly) := l.map fun t => (w ++ t.1, k*t.2)
def amplify := times []
def mul : Poly → Poly → Poly
  | [],_ => []
  | (w,c)::u,v => times w c v ++ mul u v
def pw (l : Poly) : ℕ → Poly
  | 0 => [([],1)]
  | n+1 => mul (pw l n) l
def degree (l : Poly) (d : ℕ) : Prop := ∀ t ∈ l, t.1.length ≤ d
def part (l : Poly) := l.filter (fun t => decide (ev t.1 fst%2 = 0 ∧ ev t.1 snd%2 = 0))

section
variable {K : Type} [CommRing K] (x : Letter → K)
theorem plus (u v : Poly) : evl x (u++v) = evl x u + evl x v := by
  unfold evl
  induction u with
  | nil => simp [weigh]
  | cons a u ih =>
    obtain ⟨w,k⟩ := a
    rw [List.cons_append,weigh,ih,weigh,add_assoc]

theorem shift (w : Word) (c : ℤ) (v : Poly) :
    evl x (times w c v) = c * atWord x w * evl x v := by
  unfold evl times
  induction v with
  | nil => simp [weigh]
  | cons a v ih =>
    obtain ⟨y,k⟩ := a
    simp only [List.map_cons,weigh,Int.cast_mul,ih]
    rw [show atWord x (w ++ y) = atWord x w * atWord x y by simp [atWord]]
    ring

theorem scalar_ev (c : ℤ) (l : Poly) : evl x (amplify c l) = c * evl x l := by
  rw [amplify,shift]
  simp [atWord]

theorem times_ev (u v : Poly) : evl x (mul u v) = evl x u * evl x v := by
  induction u with
  | nil => simp [evl,mul,weigh]
  | cons a u ih =>
    obtain ⟨w,k⟩ := a
    rw [mul,plus,shift,ih]
    simp only [evl,weigh,add_mul]

theorem powers (u : Poly) (n : ℕ) : evl x (pw u n) = (evl x u)^n := by
  induction n with
  | zero => simp [evl,weigh,pw,atWord]
  | succ n ih => rw [pw,times_ev,ih,pow_succ]
end

theorem size_plus (u v : Poly) : size (u++v) = size u + size v := by
  induction u with
  | nil => simp [size]
  | cons a u ih => obtain ⟨w,k⟩ := a; rw [List.cons_append,size,ih,size,add_assoc]

theorem size_shift (w : Word) (k : ℤ) (l : Poly) :
    size (times w k l) = k.natAbs * size l := by
  unfold times
  induction l with
  | nil => simp [size]
  | cons a l ih =>
    obtain ⟨v,c⟩ := a
    simp only [List.map_cons,size,ih,Int.natAbs_mul,mul_add]

theorem size_mul (u v : Poly) : size (mul u v) = size u * size v := by
  induction u with
  | nil => simp [mul,size]
  | cons a u ih =>
    obtain ⟨w,k⟩ := a
    rw [mul,size_plus,size_shift,ih,size,add_mul]

theorem size_pw (u : Poly) (n : ℕ) : size (pw u n) = size u ^ n := by
  induction n with
  | zero => simp [pw,size]
  | succ n ih => rw [pw,size_mul,ih,pow_succ]

theorem size_part (l : Poly) : size (part l) ≤ size l := by
  unfold part
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨v,c⟩ := a
    rw [List.filter_cons,size]
    split
    · rw [size]; exact Nat.add_le_add_left ih _
    · exact ih.trans (Nat.le_add_left _ _)

theorem deg_plus {u v : Poly} {d : ℕ} (hu : degree u d) (hv : degree v d) :
    degree (u++v) d :=
  fun t ht => (List.mem_append.mp ht).elim (hu t) (hv t)
theorem deg_scale {u : Poly} {d : ℕ} (k : ℤ) (hu : degree u d) :
    degree (amplify k u) d := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact hu v hv
theorem deg_mul {u v : Poly} {d e : ℕ} (hu : degree u d) (hv : degree v e) :
    degree (mul u v) (d+e) := by
  induction u with
  | nil => simp [mul,degree]
  | cons a u ih =>
    obtain ⟨w,k⟩ := a
    rw [mul]
    refine deg_plus ?_ (ih (fun t ht => hu t (List.mem_cons_of_mem _ ht)))
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    rw [List.length_append]
    exact Nat.add_le_add (hu (w,k) List.mem_cons_self) (hv s hs)

theorem deg_pw {u : Poly} (hu : degree u 1) (n : ℕ) : degree (pw u n) n := by
  induction n with
  | zero => simp [degree,pw]
  | succ n ih => rw [pw];exact deg_mul ih hu

theorem good_part {l : Poly} (hl : degree l 6) : okay (part l) := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp ht
  refine ⟨hl t h₁,?_⟩
  unfold mask
  exact of_decide_eq_true h₂

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.times_ev
