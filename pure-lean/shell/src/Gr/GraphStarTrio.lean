import GraphStarMu
import BatchPairMixed
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
open Thomson.Label725
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

namespace Trio
open Thomson.PairModel Thomson.Mix Thomson.Radix.Mixed Finset
abbrev Deg := ℕ × ℕ × ℕ
abbrev Series := List (Deg × ℤ)
def basis (p : Config) (u : Inj 3) (i : Deg) := tripleTerm p i.1 i.2.1 i.2.2 u
def totalAt (p : Config) (u : Inj 3) (v : Series) :=
    (v.map fun t => (t.2:ℝ) * basis p u t.1).sum
def lawful (v : Series) := v.all (fun a => decide
    (a.1.1 ≤ 16 ∧ a.1.2.1 ≤ 16 ∧ a.1.2.2 ≤ 16))
def record (v : Series) := v.map fun a => (tag a.1.1 a.1.2.1 a.1.2.2, a.2)

theorem fromTriple (p : Config) (v : Series) (h : lawful v = true) :
    Thomson.Radix.value (arg p) (record v) = orbit (fun u => totalAt p u v) := by
  induction v with
  | nil => simp [record,Thomson.Radix.value,orbit,totalAt]
  | cons c v ih =>
    obtain ⟨⟨a,b,d⟩,z⟩ := c
    simp only [lawful,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    change Thomson.Radix.value _ ((tag a b d,z)::record v) = _
    rw [Thomson.Radix.value,ih h.2,arg_tag p a b d h.1.1 h.1.2.1 h.1.2.2]
    simp only [totalAt,List.map_cons,List.sum_cons,basis,orbit,Finset.sum_add_distrib,
      ← Finset.mul_sum,add_div,mul_div_assoc]

def boost (a : ℤ) (s : Series) := s.map fun b => (b.1,a*b.2)
theorem scale_eval (p : Config) (u : Inj 3) (a : ℤ) (s : Series) :
    totalAt p u (boost a s) = (a:ℝ)*totalAt p u s := by
  induction s with
  | nil => simp [totalAt,boost]
  | cons t s ih =>
    simp only [totalAt,boost,List.map_cons,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih,mul_assoc,mul_add]

def mix (a b : Deg) : Series :=
  (Thomson.Radix.Curve.products a.1 b.1).flatMap fun x =>
    (Thomson.Radix.Curve.products a.2.1 b.2.1).flatMap fun y =>
      (Thomson.Radix.Curve.products a.2.2 b.2.2).map fun z =>
         ((x.1,y.1,z.1), x.2*y.2*z.2)

theorem sumFlat {α : Type} (p : Config) (u : Inj 3) (xs : List α) (f : α → Series) :
    totalAt p u (xs.flatMap f) = (xs.map fun a => totalAt p u (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [totalAt,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢; rw [ih]

theorem mix_eval (p : Config) (u : Inj 3) (a b : Deg) :
    totalAt p u (mix a b) = 8 * basis p u a * basis p u b := by
  let f := edgeValue p 0 1 u
  let g := edgeValue p 0 2 u
  let h := edgeValue p 1 2 u
  have m (i j : ℕ) (z : ℝ) := Thomson.Radix.Curve.products_eval z i j
  have x : (Thomson.Radix.value f (Thomson.Radix.Curve.products a.1 b.1)) = 2*f a.1*f b.1 := m _ _ _
  have y : (Thomson.Radix.value g (Thomson.Radix.Curve.products a.2.1 b.2.1)) =
    2*g a.2.1*g b.2.1 := m _ _ _
  have z : (Thomson.Radix.value h (Thomson.Radix.Curve.products a.2.2 b.2.2)) =
    2*h a.2.2*h b.2.2 := m _ _ _
  change totalAt p u (mix a b) = 8 * (f a.1*g a.2.1*h a.2.2) * (f b.1*g b.2.1*h b.2.2)
  have be (r t s : ℕ) : basis p u (r,t,s) = f r*g t*h s := rfl
  trans Thomson.Radix.value f (Thomson.Radix.Curve.products a.1 b.1) *
        Thomson.Radix.value g (Thomson.Radix.Curve.products a.2.1 b.2.1) *
        Thomson.Radix.value h (Thomson.Radix.Curve.products a.2.2 b.2.2)
  · simp only [mix,Thomson.Radix.Curve.products,List.flatMap_cons,List.flatMap_nil,List.map_cons,
      List.map_nil,List.nil_append,List.cons_append,totalAt,List.sum_cons,List.sum_nil,be,
      Thomson.Radix.value,one_mul,Int.cast_one,mul_one,add_zero]
    ring
  · rw [x,y,z]; ring

def prod (a b : Series) := a.flatMap fun x => b.flatMap fun y => boost (x.2*y.2) (mix x.1 y.1)
theorem prod_eval (p : Config) (u : Inj 3) (a b : Series) :
    totalAt p u (prod a b) = 8 * totalAt p u a * totalAt p u b := by
  rw [prod,sumFlat]
  simp only [sumFlat,scale_eval,mix_eval,Int.cast_mul]
  induction a with
  | nil => simp [totalAt]
  | cons x a ih =>
    simp only [List.map_cons,List.sum_cons,totalAt] at ih ⊢
    rw [ih,mul_add,add_mul]
    congr 1
    clear ih
    induction b with
    | nil => simp
    | cons y b ihb =>
      simp only [List.map_cons,List.sum_cons]
      rw [mul_add]
      rw [ihb]
      ring

def coefficient : Family → Series
 | .unit => [((0,0,0),500000)]
 | .edge => [((0,0,0),250000),((2,0,0),-250000)]
 | .gram => [((0,0,0),-250000),((2,0,0),-250000),((0,2,0),-250000),
     ((0,0,2),-250000),((1,1,1),1000000)]
 | .cap => [((0,0,0),283449),((1,0,0),-500000)]
theorem coeff_eval (p : Config) (u : Inj 3) (f : Family) :
    totalAt p u (coefficient f) =
      500000 * weight3 (D p (u 0) (u 1)) (D p (u 0) (u 2)) (D p (u 1) (u 2)) f := by
  cases f <;> norm_num [totalAt,coefficient,basis,weight3,delta,D,tripleTerm,factorT,
    seqT,Thomson.Sem.cheb] <;> ring

def both (f : Family) (a : ℕ → Series) (i j : ℕ) := prod (coefficient f) (prod (a i) (a j))
theorem cones {p : Config} (hp : physical p Face725) (f : Family) (a : ℕ → Series)
    (ha : ∀ i j, lawful (both f a i j) = true) :
    Columns (fun i j => Thomson.Radix.value (arg p) (record (both f a i j))) := by
  let F : Inj 3 → Kernel := fun u => fun i j => totalAt p u (both f a i j)
  have pos (u : Inj 3) : Columns (F u) := by
    have hi : u 0 ≠ u 1 := u.injective.ne (by decide)
    have hm := wt_pos hp (u 0) (u 1) (u 2) hi f
    refine ((Columns.vec (fun j => totalAt p u (a j))).times
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 32000000) hm)).transport ?_
    intro i j
    simp only [F,both,prod_eval,coeff_eval]
    ring
  have s := Average.gather Finset.univ F (fun u _ => pos u)
  refine (s.times (by positivity : (0:ℝ) ≤ 1/(Fintype.card (Inj 3):ℝ))).transport ?_
  intro i j
  rw [fromTriple p _ (ha i j),orbit,one_div,div_eq_mul_inv,mul_comm]
end Trio
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Trio.cones
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Trio.prod_eval
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Trio.fromTriple
