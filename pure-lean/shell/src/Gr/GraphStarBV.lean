import GraphStarMu
import BatchPairProj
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

namespace Harm
open Finset Thomson.PairModel Thomson.CapHigh
open Thomson.StarInst (qreal)
open Thomson.Radix.Four

theorem fin11 (f : Fin 11 → ℝ) :
    (∑ j ∈ range 11, f (ix j)) = ∑ j, f j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ix j)) 11]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (Fin.ext (Nat.mod_eq_of_lt i.isLt))

def formula (k i j : ℕ) := Thomson.PairModel.pole k (fun n x => x^n) i j
theorem matchBv {p : Config} (hp : physical p Face725) (k i j : ℕ) :
    Bv p k i j = bvEval p (formula k i j) := by
  rw [bv_normalization hp.1]
  simp only [Bv,avg,collect,tripleH,sandwich, Fintype.sum_prod_type]
  have hsum (f : ℕ → ℝ) : (∑ a ∈ range 11, f a) = ∑ a : Fin 11, f a.val :=
    (Fin.sum_univ_eq_sum_range f 11).symm
  simp_rw [hsum]
  have atIndex (a : Fin 11) : ix a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simp only [atIndex]
  rw [one_div,div_eq_mul_inv,mul_comm]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun z _ => ?_)))
  simp only [byTriple,formula,Thomson.PairModel.pole]
  rw [TT_symm p y x,TT_symm p z x]
  rfl

def recur (i j : ℕ) : ℕ → Vec
 | 0 => raw i j
 | 1 => q 0 (raw i j)
 | k+2 => plus (q 1 (recur i j (k+1))) (Thomson.Radix.Four.d (recur i j k))

def validRecur (i j : ℕ) (k : ℕ) :=
  decide (i ≤ 12 ∧ j ≤ 12) && (List.range k).all (fun r => light (recur i j r))

theorem evalStep (i j k : ℕ) (h : validRecur i j k = true) (x y z : ℝ) :
    Thomson.Radix.value (mon x y z) (recur i j k) = formula k i j x y z := by
  have val (n : ℕ) (hn : n ≤ k) : validRecur i j n = true := by
    simp only [validRecur,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h ⊢
    exact ⟨h.1,fun t ht => h.2 t (by omega)⟩
  have seen (r : ℕ) (hr : r < k) : light (recur i j r) = true := by
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r (List.mem_range.mpr hr)
  have base : Thomson.Radix.value (mon x y z) (raw i j) = x^i*y^j := by
    obtain ⟨hi,hj⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    simp [raw,Thomson.Radix.value,mon, show (16*i+j)/16%16=i by omega,
      show (16*i+j)%16=j by omega,show (16*i+j)/256=0 by omega]
  clear h
  induction k using Nat.twoStepInduction with
  | zero => rw [recur,base];simp [formula,Thomson.PairModel.pole,qreal]
  | one =>
    have hl : light (raw i j) = true := by simpa only [recur] using (seen 0 (by decide))
    rw [recur,eval_q _ _ _ _ _ hl,base]
    simp only [formula,Thomson.PairModel.pole,coef,if_pos,qreal]
    ring
  | more k ih1 ih2 =>
    have s (n : ℕ) (hn : n ≤ k+2) : ∀ a, a ≤ n → validRecur i j a = true :=
      fun a ha => val a (by omega)
    have l (n : ℕ) (hn : n ≤ k+2) : ∀ a, a < n → light (recur i j a) = true :=
      fun a ha => seen a (by omega)
    rw [recur,plus,Collection.join_eval,eval_q _ _ _ _ _ (seen _ (by omega)),
      eval_d _ _ _ _ (seen _ (by omega)),ih2 (s _ (by omega)) (l _ (by omega)),
      ih1 (s _ (by omega)) (l _ (by omega))]
    simp only [formula,Thomson.PairModel.pole,coef,if_neg (by decide : 1 ≠ 0),qreal]
    ring

def go (i : ℕ) (v : Vec) := onePass (Thomson.Radix.Mixed.push (current i) v)
def ok (v : Vec) := v.all fun t => good t.1

def triple (v : Vec) := go 2 (go 1 (go 0 v))
def apply4 (v : Vec) := go 3 (triple v)
def admissible (v : Vec) := ok v && ok (go 0 v) && ok (go 1 (go 0 v)) && ok (triple v)

theorem collapsePrice {p : Config} (hp : physical p Face725) (v : Vec)
    (h : admissible v = true) :
    Thomson.Radix.value (sample p) (apply4 v) =
      (180*2^36) * bvEval p (fun x y z => Thomson.Radix.value (mon x y z) v) := by
  simp only [admissible,Bool.and_eq_true,ok] at h
  have ev (x y z : ℝ) :
      Thomson.Radix.value (ax3 x y z) (triple v) = 2^36 * Thomson.Radix.value (mon x y z) v := by
    unfold triple
    rw [go,one_val,Thomson.Radix.Mixed.send_eval h.1.2 (ax3_eq x y z),
       go,one_val,Thomson.Radix.Mixed.send_eval h.1.1.2 (ax2_eq x y z),
       go,one_val,Thomson.Radix.Mixed.send_eval h.1.1.1 (ax1_eq x y z)]
    ring
  rw [apply4,go,one_val,Thomson.Radix.Mixed.send_eval h.2 (collapse_eval p),obs_value hp.1]
  simp only [bv_normalization hp.1,byTriple,ev,← Finset.mul_sum,mul_div_assoc,mul_assoc]

def test (k n : ℕ) := (List.range n).all fun i =>
  (List.range n).all fun j => validRecur i j k && admissible (recur i j k)
def kernel (k n : ℕ) (i j : ℕ) := apply4 (recur (i%n) (j%n) k)
theorem okBV {p : Config} (hp : physical p Face725) (k n : ℕ) (hn : 0 < n)
    (h : test k n = true) :
    Columns (fun i j => Thomson.Radix.value (sample p) (kernel k n i j)) := by
  have pull {F : Kernel} (hf : Columns F) :
      Columns (fun i j => F (i%n) (j%n)) := by
    induction hf with
    | vec f => exact Columns.vec (fun i => f (i%n))
    | plus _ _ a b => exact a.plus b
    | times hc _ a => exact a.times hc
  refine ((pull (bv_pos hp k)).times (by norm_num : (0:ℝ) ≤ 180*2^36)).transport ?_
  intro i j
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h _
    (List.mem_range.mpr (Nat.mod_lt i hn))) _ (List.mem_range.mpr (Nat.mod_lt j hn)))
  rw [kernel,collapsePrice hp _ hy,matchBv hp]
  simp_rw [evalStep _ _ _ hx]

end Harm
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Harm.okBV
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Harm.matchBv
