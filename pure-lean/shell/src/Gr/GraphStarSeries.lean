import GraphStarLeading
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
open Finset Thomson.Solid Thomson.Solid.Jet
open Thomson.Solid.Filter (point coeff moments)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option Elab.async false

def c₀ (l k : ℕ) : ℤ := (if k%2 == 0 then 1 else -1) * coeffMag l k
def c₁ (l k r a b : ℕ) : ℤ :=
  c₀ l k * (l-2*k).choose r * k.choose a * (k-a).choose b * 2^a

abbrev Entry4 := ℕ × ℕ × ℕ × ℕ × ℤ
def term (l k r a b : ℕ) : Entry4 := (r+a+2*b,r,l-2*k-r,a,c₁ l k r a b)
def expansion (l : ℕ) : List Entry4 :=
  (List.range (l/2+1)).flatMap fun k =>
    (List.range (l-2*k+1)).flatMap fun r =>
      (List.range (k+1)).flatMap fun a =>
        (List.range (k-a+1)).map fun b => term l k r a b

def value4 (z : Six) (y : ℝ) (t : Entry4) : ℝ :=
   (t.2.2.2.2:ℝ) * z.p^t.2.1 * z.q^t.2.2.1 * z.v^t.2.2.2.1 * y^t.1

theorem valid (l : ℕ) (t : Entry4) (h : t ∈ expansion l) :
    t.1 ≤ l ∧ t.2.1+t.2.2.1+t.2.2.2.1 ≤ l := by
  simp only [expansion,List.mem_flatMap,List.mem_map,List.mem_range] at h
  obtain ⟨k,hk,r,hr,a,ha,b,hb,rfl⟩ := h
  dsimp only [term]
  omega

theorem appendSum {α : Type} (s : List α) (f : α → List Entry4) (g : Entry4 → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun i => ((f i).map g).sum)).sum := by
  induction s <;> simp_all

theorem rangeValue (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem evalSlice (z : Six) (l : ℕ) (y : ℝ) :
    ((expansion l).map (value4 z y)).sum = slice z l y := by
  simp only [expansion,appendSum,List.map_map,Function.comp_def,slice,rangeValue]
  refine sum_congr rfl fun k hk => ?_
  rw [add_pow (y*z.p),sum_mul,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  unfold Jet.length
  rw [add_comm (y^2+1),add_pow (2*y*z.v),mul_sum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [add_pow (y^2),mul_sum,sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have sign : ((if k%2 == 0 then 1 else -1 : ℤ):ℝ) = signK k := by
    unfold signK
    split <;> norm_num
  simp only [value4,term,c₁,c₀,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sign,
    pow_add,pow_mul,mul_pow,one_pow]
  push_cast
  ring

def piece (z : Six) (i h : ℕ) (t : Entry4) : ℝ :=
  if t.1 = i then (t.2.2.2.2:ℝ) * z.p^t.2.1 * z.q^t.2.2.1 * z.v^(t.2.2.2.1+h)
  else 0

theorem atom_entry (z : Six) (l i h : ℕ) (hl : l ≤ 16) (hi : i ≤ 16) :
    couple false l (atom l 0) (atom i h) z =
      ((expansion l).map (piece z i h)).sum := by
  unfold couple
  rw [sum_comm]
  have row (j : ℕ) : (∑ u ∈ range 17,
      atom l 0 z.u u * z.op false l (point u) (point j) * atom i h z.v j) =
        slice z l (point j) * atom i h z.v j := by
    rw [← sum_mul,← extract z l hl]
    simp only [mass,atom,pow_zero,one_mul]
  simp_rw [row,← evalSlice]
  generalize he : expansion l = ts
  have hv (t : Entry4) (ht : t ∈ ts) : t.1 ≤ 16 := by
    exact (valid l t (he.symm ▸ ht)).1.trans hl
  clear he
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    rw [ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))]
    congr 1
    have hj := moments hi t.1 (hv t (List.mem_cons_self ..))
    simp only [value4,atom,piece,pow_add]
    conv_lhs =>
      arg 2
      ext j
      rw [show (t.2.2.2.2:ℝ)*z.p^t.2.1*z.q^t.2.2.1*z.v^t.2.2.2.1*point j^t.1 *
        (z.v^h * coeff i j) = ((t.2.2.2.2:ℝ)*z.p^t.2.1*z.q^t.2.2.1*(z.v^t.2.2.2.1*z.v^h)) *
          (coeff i j * point j^t.1) by ring]
    rw [← mul_sum,hj]
    split <;> ring
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.Apex.atom_entry
