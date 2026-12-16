import BatchWave
import HarmonicBottle
import HarmonicChain

-- HarmonicReceipt

namespace Thomson.Radix.Fan
open Thomson.Solid Thomson.Solid.Jet Finset
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000

theorem clean_eval (z : Six) (v : UV) : uv z (clean v) = uv z v := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    obtain ⟨i,j,n⟩ := x
    by_cases h : n=0 <;> simp only [clean,List.filter_cons,bne_iff_ne,ne_eq,h,
      if_true,if_false,not_true_eq_false,uv,Int.cast_zero,zero_mul,zero_add] at ih ⊢ <;>
        first | exact ih | simp [ih,h,uv]

theorem test_grid {x y : Frame} {n : ℕ} (h : gridEq n x y = true) (z : Six) :
    ∀ i ≤ n, ∀ j ≤ n, layer z x i j = layer z y i j := by
  simp only [gridEq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  intro i hi j hj
  rw [layer,layer,← h i (by omega) j (by omega),clean_eval]

theorem from_archive {t : Input} {x : Archive} (hx : safe t x = true) (z : Six)
    (k : ℕ) (hk : k ≤ t.l / 2) :
    ∀ i ≤ t.l-2*k, ∀ j ≤ t.l-2*k,
      layer z (run t.initial k) i j = layer z (x.cell k) i j := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hx
  induction k with
  | zero => exact test_grid hx.1 z
  | succ n ih =>
    intro i hi j hj
    refine Eq.trans ?_ (test_grid (hx.2 n hk) z i hi j hj)
    rw [run,Archive.next,raised,raised]
    unfold moveX moveY
    have hp := ih (by omega)
    simp (disch := omega) only [hp]

def mark (z : Six) : ℕ → ℝ
  | 0 => 1
  | 1 => z.nn
  | 2 => d00 z
  | 3 => d01 z
  | 4 => d10 z
  | 5 => d11 z
  | _ => 0
def cost (z : Six) (ix : ℕ) (A : Frame) :=
  mark z (ix%6) * spread z (ix/6) (layer z A)
def Ray.spot (z : Six) (r : Ray) := (r.amount:ℝ) * cost z r.id r.A
def allcost (z : Six) (xs : List Ray) := (xs.map (Ray.spot z)).sum

theorem component_apply {c : ℕ} (h : c < 6) (m : ℕ) (r : ℤ) (A : Frame) (z : Six) :
    Ray.spot z (component c m r A) = (r:ℝ) * (mark z c * spread z m (layer z A)) := by
  simp only [Ray.spot,component,cost,Nat.mul_comm m 6,Nat.mul_add_mod,
    Nat.mod_eq_of_lt h,Nat.mul_add_div (by decide : 0<6),Nat.div_eq_of_lt h,Nat.add_zero]
theorem family_cost (o : Bool) (m : ℕ) (b : ℤ) (A : Frame) (z : Six) :
    allcost z (family o m b A) = (b:ℝ)*partialPrice o z m (layer z A) := by
  cases o <;>
    simp only [allcost,family,Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,component_apply (by decide : 0 < 6),component_apply (by decide : 1 < 6),
      component_apply (by decide : 2 < 6),component_apply (by decide : 3 < 6),component_apply (by decide : 4 < 6),
      component_apply (by decide : 5 < 6),mark,partialPrice,ddSpread,Int.cast_mul,Int.cast_natCast] <;> unfold layer <;> ring!

theorem allcost_append (z : Six) (x y : List Ray) :
    allcost z (x++y) = allcost z x + allcost z y := by
  simp only [allcost,List.map_append,List.sum_append]

theorem allcost_map (z : Six) (f : ℕ → List Ray) (n : ℕ) :
    allcost z ((List.range n).flatMap f) = ∑ k ∈ range n, allcost z (f k) := by
  induction n with
  | zero => simp [allcost]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,allcost_append,ih,sum_range_succ]
    simp

theorem staged_apply {t : Input} {x : Archive} (hx : safe t x = true) (z : Six) :
    allcost z (staged t x) = t.runVal z := by
  rw [staged,allcost_map,Input.runVal]
  refine sum_congr rfl fun k hk => ?_
  rw [family_cost,signed_cast _ _ hk]
  exact congrArg (fun y : ℝ => signK k * (coeffMag t.l k:ℝ) * y)
    (partial_congr z _ (from_archive hx z k (by simpa using mem_range.mp hk))).symm

abbrev Book := List (Input × Archive)
def attached (v : Book) := v.flatMap fun t => staged t.1 t.2
theorem book_pos {p : Configuration 11} (hs : OnUnitSphere p) {v : Book}
    (h : ∀ t ∈ v, t.1.valid ∧ safe t.1 t.2 = true) :
    0 ≤ physical p (fun z => allcost z (attached v)) := by
  induction v with
  | nil => simp [attached,allcost,physical]
  | cons a v ih =>
    have ha := h a List.mem_cons_self
    have hr := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change 0 ≤ physical p (fun z => allcost z (staged a.1 a.2 ++ attached v))
    simp_rw [allcost_append,staged_apply ha.2]
    rw [phy_plus]
    exact add_nonneg (from_input hs ha.1) hr
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.book_pos

-- HarmonicTrace
namespace Thomson.Radix.Fan
open Finset Thomson.Solid.Jet
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

theorem combined_cons (z : Six) (r : Ray) (xs : List Ray) (i j : ℕ) :
    layer z (combined (r::xs)) i j =
      (r.amount:ℝ)*layer z r.A i j + layer z (combined xs) i j := by
  simp only [layer,combined]
  split
  · next he => simp [he]
  · simp only [blend,add_apply,translate_eval,pow_zero,mul_one]
theorem collect_eq (z : Six) (ix : ℕ) (xs : List Ray) :
    cost z ix (collect xs ix) = allcost z (xs.filter fun r => r.id == ix) := by
  unfold collect
  induction xs with
  | nil =>
    simp [cost,combined,layer,spread,uv,allcost]
  | cons r xs ih =>
    by_cases h : r.id = ix
    · simp only [List.filter_cons,beq_iff_eq,if_pos h]
      have e (rs : List Ray) : layer z (combined (r::rs)) = fun i j =>
          (r.amount:ℝ)*layer z r.A i j + layer z (combined rs) i j := by
        ext i j; exact combined_cons z r rs i j
      have he (ys : List Ray) : allcost z (r::ys) = Ray.spot z r + allcost z ys := rfl
      rw [he,← ih,Ray.spot,h]
      simp only [cost,e,spread_add,spread_scale]
      ring
    · simp only [List.filter_cons,beq_iff_eq,if_neg h]
      exact ih

theorem marked_sum (z : Six) (xs : List Ray) (h : ranged xs = true) :
    (∑ i ∈ range 102, cost z i (collect xs i)) = allcost z xs := by
  simp_rw [collect_eq]
  induction xs with
  | nil => simp [allcost]
  | cons r t ih =>
    have hk : r.id < 102 ∧ ranged t = true := by
      simpa only [ranged,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using h
    have he (i : ℕ) : allcost z ((r::t).filter fun a => a.id == i) =
        (if r.id=i then Ray.spot z r else 0) + allcost z (t.filter fun a => a.id == i) := by
      by_cases hr : r.id=i <;> simp only [List.filter_cons,beq_iff_eq,hr,
        if_true,if_false,allcost,List.map_cons,List.sum_cons,zero_add]
    simp_rw [he]
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_range.mpr hk.1),ih hk.2]
    rfl

def priceTrace (z : Six) : ℕ → List Raw → ℝ
  | _,[] => 0
  | i,a::rs => cost z i (raw a) + priceTrace z (i+1) rs

theorem trace_price {v : List Ray} {i : ℕ} {rs : List Raw} (h : Traced v i rs) (z : Six) :
    (∑ k ∈ range i, cost z k (collect v k)) + priceTrace z i rs =
    ∑ k ∈ range 102, cost z k (collect v k) := by
  induction h with
  | nil => simp [priceTrace]
  | @more i a t hc _ ih =>
    rw [sum_range_succ] at ih
    have ha : cost z i (collect v i) = cost z i (raw a) := by
      unfold cost
      rw [spread_congr z (test_grid hc z)]
    rw [ha] at ih
    rw [priceTrace,← add_assoc,ih]

theorem trace_pos {p : Configuration 11} (hs : OnUnitSphere p) {v : Book}
    (h : ∀ t ∈ v, t.1.valid ∧ safe t.1 t.2 = true) (hr : ranged (attached v) = true)
    {rs : List Raw} (he : Traced (attached v) 0 rs) :
    0 ≤ physical p (fun z => priceTrace z 0 rs) := by
  refine (book_pos hs h).trans_eq ?_
  apply congrArg (physical p)
  funext z
  have hp := trace_price he z
  rw [marked_sum z _ hr] at hp
  simpa only [range_zero,sum_empty,zero_add] using hp.symm
end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.trace_pos
