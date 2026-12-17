import EarlyJetPrice74Checks
/-! Split the ordinary budget proof into small integer statements. The
prefix split is checked on the actual term list, never assumed. -/
namespace Thomson.EarlyJet.Price74
open Frame33 Frame33.KL
structure Receipt where
  ctr : Int
  slope : List Int
  err : Int

def Receipt.lin (v : Receipt) (j : Fin 19) := v.slope.getD j.val 0

def tracks (p : Local) (v : Receipt) : Prop :=
  (p.terms.drop 5).all (fun t => decide (2 ≤ t.deg)) = true ∧
  p.fixed = v.ctr ∧ p.loss = v.err ∧
  ∀j, ((p.terms.take 5).map fun t => t.first p j).sum = v.lin j
instance (p : Local) (v : Receipt) : Decidable (tracks p v) :=
 by unfold tracks;infer_instance

def cash (d : Fin 55 → Receipt) := Frame33.Norm.total fun n => (d n).ctr
def slopes (d : Fin 55 → Receipt) (j : Fin 19) :=
  Frame33.Norm.total fun n => (d n).lin j
def spent (d : Fin 55 → Receipt) := Frame33.Norm.total fun n => (d n).err
def linCash (d : Fin 55 → Receipt) : Int :=
  Frame33.Norm.total fun j => ((slopes d j).natAbs:Int)
def Fits (d : Fin 55 → Receipt) : Prop :=
  (40596450508190617 + 33*10^4 - 138*10^9) * B^2 ≤
    (cash d * B - linCash d - spent d) * 10^15
instance (d : Fin 55 → Receipt) : Decidable (Fits d) := by unfold Fits;infer_instance

theorem first_ok {p : Local} {v : Receipt} (h : tracks p v) (j : Fin 19) : p.first j = v.lin j := by
  have ht : ∀ ts : List Term, ts.all (fun t => decide (2 ≤ t.deg)) = true →
      (ts.map fun t => t.first p j).sum = 0 := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro hh
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hh
      have he : t.deg ≠ 1 := by have := hh.1;omega
      rw [List.map_cons,List.sum_cons]
      simp only [Term.first,if_neg he]
      simp only [Term.first] at ih
      rw [Int.zero_add,ih hh.2]
  unfold Local.first
  rw [← List.take_append_drop 5 p.terms,List.map_append,List.sum_append,ht _ h.1,Int.add_zero]
  exact h.2.2.2 j

theorem fees_of_table {d : Fin 55 → Local} {v : Fin 55 → Receipt}
    (h : ∀ i, tracks (d i) (v i)) (hf : Fits v) : Fees d := by
  have h0 : fixed d = cash v := congrArg Frame33.Norm.total (funext fun i => (h i).2.1)
  have h1 (j) : grad d j = slopes v j :=
    congrArg Frame33.Norm.total (funext fun i => first_ok (h i) j)
  have h2 : totalLoss d = spent v := congrArg Frame33.Norm.total (funext fun i => (h i).2.2.1)
  have h3 : linear d = linCash v := by simp only [linear,linCash,h1]
  rw [Fees,h0,h2,h3]
  exact hf

end Thomson.EarlyJet.Price74
