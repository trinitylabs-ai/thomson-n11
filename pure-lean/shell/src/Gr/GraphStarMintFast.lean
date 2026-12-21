import GraphStarCast
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false

open Thomson.G725
namespace Plate
open Trio (Series Deg)
def evaluate (x : ℕ → ℝ) (v : Series) :=
  Thomson.Radix.value x (Trio.recordT v)
theorem evalSum (x : ℕ → ℝ) (s t : Series) :
    evaluate x (s++t) = evaluate x s + evaluate x t := by
  rw [evaluate,Trio.recordT,List.map_append,eval_app]
  rfl
theorem evalTimes (x : ℕ → ℝ) (a : ℤ) (s : Series) :
    evaluate x (Trio.boost a s) = (a:ℝ)*evaluate x s := by
  induction s with
  | nil => simp [evaluate,Trio.boost,Trio.recordT,Thomson.Radix.value]
  | cons t s ih =>
    simp only [evaluate,Trio.boost,Trio.recordT,List.map_cons,Thomson.Radix.value,Int.cast_mul] at ih ⊢
    rw [ih,mul_add,mul_assoc]
theorem evalLoop {α : Type} (x : ℕ → ℝ) (vs : List α) (f : α → Series) :
    evaluate x (vs.flatMap f) = (vs.map (fun a => evaluate x (f a))).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons,evalSum,ih,List.map_cons,List.sum_cons]

def atNode (x : ℕ → ℝ) (u : Series) (d : Deg) :=
  (u.map fun a => (a.2:ℝ)*evaluate x (Trio.mix a.1 d)).sum
def apply3 (x : ℕ → ℝ) (u v : Series) :=
  (v.map (fun a => (a.2:ℝ)*atNode x u a.1)).sum

private theorem exchangeSum {α β : Type} (l : List α) (r : List β) (f : α → β → ℝ) :
    (l.map fun a => (r.map (f a)).sum).sum =
      (r.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons b r hr =>
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,zero_add] at hr ⊢
      exact hr
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction r with
    | nil => simp
    | cons b r hr =>
      simp only [List.map_cons,List.sum_cons] at hr ⊢
      rw [add_add_add_comm,hr]
private theorem scaleSum {α : Type} (r : List α) (s : ℝ) (f : α → ℝ) :
    (r.map fun a => s * f a).sum = s * (r.map f).sum := by
  induction r with
  | nil => simp
  | cons a r hr => rw [List.map_cons,List.sum_cons,hr,List.map_cons,List.sum_cons,mul_add]
theorem weighted (x : ℕ → ℝ) (u v : Series) :
    evaluate x (Trio.prod u v) = apply3 x u v := by
  rw [Trio.prod,evalLoop]
  simp only [evalLoop,evalTimes,Int.cast_mul,apply3,atNode]
  rw [exchangeSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [← scaleSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [mul_comm (a.2:ℝ),mul_assoc]
theorem appAdd (x : ℕ → ℝ) (u v w : Series) :
    apply3 x u (v++w) = apply3 x u v + apply3 x u w := by simp [apply3]
theorem appLoop {α : Type} (x : ℕ → ℝ) (u : Series) (vs : List α) (f : α → Series) :
    apply3 x u (vs.flatMap f) = (vs.map (fun a => apply3 x u (f a))).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.flatMap_cons,appAdd,ih,List.map_cons,List.sum_cons]
theorem appTimes (x : ℕ → ℝ) (u : Series) (a : ℤ) (s : Series) :
    apply3 x u (Trio.boost a s) = (a:ℝ)*apply3 x u s := by
  induction s with
  | nil => simp [apply3,Trio.boost]
  | cons t s ih =>
    simp only [apply3,Trio.boost,List.map_cons,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih,mul_add,mul_assoc]

def tabBasis (c : Digits.Code) (b : ℕ) (u : Series) (d : Deg) :=
  Digits.linear Prod.snd (fun a => Digits.line c b (Trio.recordT (Trio.mix a.1 d))) u
theorem tabProof (x : ℕ → ℝ) (c : Digits.Code) (b : ℕ) (u : Series) (d : Deg) :
    Digits.Holds (c.arg x) b (tabBasis c b u d) (atNode x u d) :=
  Digits.linear_ok (b := b) (x := c.arg x) u Prod.snd
    (fun a => Digits.line c b (Trio.recordT (Trio.mix a.1 d))) (fun a => evaluate x (Trio.mix a.1 d))
    (fun a _ => spelled c x b (Trio.recordT (Trio.mix a.1 d)))

def push (table : Deg → Digits.Sum) (v : Series) :=
  Digits.linear Prod.snd (fun (a : Deg × ℤ) => table a.1) v
def apply2 (table : Deg → Digits.Sum) (v w : Series) :=
  Digits.accum (fun a : Deg × ℤ => Digits.linear
    (fun d : Deg × ℤ => a.2*d.2) (fun d => push table (Trio.mix a.1 d.1)) w) v

theorem apply2_ok {x y : ℕ → ℝ} {b : ℕ} (table : Deg → Digits.Sum) (u v w : Series)
    (h : ∀ d, Digits.Holds y b (table d) (atNode x u d)) :
    Digits.Holds y b (apply2 table v w) (evaluate x (Trio.prod u (Trio.prod v w))) := by
  rw [weighted,Trio.prod,appLoop]
  simp only [appLoop,appTimes]
  refine Digits.accum_ok (x := y) (b := b) v
    (fun t => Digits.linear (fun a : Deg × ℤ => t.2*a.2)
        (fun a => push table (Trio.mix t.1 a.1)) w)
    (fun t => (w.map fun a => ((↑(t.2*a.2)):ℝ)*apply3 x u (Trio.mix t.1 a.1)).sum) ?_
  intro t _
  refine Digits.linear_ok (x := y) (b := b) w (fun a => t.2*a.2)
    (fun a => push table (Trio.mix t.1 a.1)) (fun a => apply3 x u (Trio.mix t.1 a.1)) ?_
  intro a _
  exact Digits.linear_ok (x := y) (b := b) (Trio.mix t.1 a.1) Prod.snd (fun q => table q.1)
    (fun q => atNode x u q.1) (fun q _ => h q.1)

theorem form {j : ℕ} (hj : j ∈ Trio.indices) (x : ℕ → ℝ)
    (c : Digits.Code) (b : ℕ) (i k : ℕ) :
    Digits.Holds (c.arg x) b
      (apply2 (tabBasis c b (Trio.coefficient (Global.fam j))) (Trio.get j i) (Trio.get j k))
      (Thomson.Radix.value x (basis j i k)) := by
  rw [basis,if_pos hj]
  exact apply2_ok (x := x) (y := c.arg x) (b := b) (tabBasis c b (Trio.coefficient (Global.fam j))) (Trio.coefficient (Global.fam j)) (Trio.get j i) (Trio.get j k) (tabProof x c b (Trio.coefficient (Global.fam j)))

def tabFits (j : ℕ) (w : Window) (i k : ℕ) :=
  fits (apply2 (tabBasis w.loan w.b (Trio.coefficient (Global.fam j))) (Trio.get j i) (Trio.get j k))
      (w.ys i k)
def quickRow (j : ℕ) (w : Window) (i : ℕ) :=
  (List.range (i+1)).all (tabFits j w i)
theorem fastProof {j : ℕ} {w : Window} (hj : j ∈ Trio.indices)
    (ok : (List.range w.count).all (quickRow j w) = true) : Sound j w := by
  intro x i k hk hi
  apply fit (form hj x w.loan w.b i k)
  have h : quickRow j w i = true := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  exact List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.form
