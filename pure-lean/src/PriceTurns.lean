import GraphSeven
import SharedPrice13

namespace Thomson.Price13.Turns
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

private def triOK (f : Triangle) : Prop :=
  f.i < 11 ∧ f.j < 11 ∧ f.k < 11 ∧
  (let a := node f.i; let b := node f.j; let c := node f.k
   asFace f = (a,b,c) ∨ asFace f = (b,c,a) ∨ asFace f = (c,a,b) ∨
   asFace f = (a,c,b) ∨ asFace f = (b,a,c) ∨ asFace f = (c,b,a))
private instance (f : Triangle) : Decidable (triOK f) := by unfold triOK; infer_instance

private def legal (m : Chart) : Prop :=
  m.labels = List.ofFn (fun i : Fin 11 => label m i.val) ∧
  (∀ f ∈ m.faces, triOK f) ∧ (m.faces.map asFace).Nodup ∧
  ∀ f ∈ m.faces.map asFace, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2

private instance (m : Chart) : Decidable (legal m) := by unfold legal; infer_instance

set_option maxHeartbeats 0 in
private theorem legal_charts (g : ℕ) (hg : g ∈ chosen) : legal (chart g) := by
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

noncomputable section

private def weight (p : Rates) (m : Chart) (i : Fin 11) : ℝ :=
  2*10^20*(p.alpha.getD (label m i.val) 0 : ℝ)

private def arc (x : Configuration 11) (w : Fin 11 → ℝ) (i j k : Fin 11) : ℝ :=
  w i * arccos (cosGap x i j k)

private def triple (x : Configuration 11) (w : Fin 11 → ℝ) (f : Face) : ℝ :=
  arc x w f.1 f.2.1 f.2.2 + arc x w f.2.1 f.2.2 f.1 + arc x w f.2.2 f.1 f.2.1

private theorem arc_symm (x : Configuration 11) (w : Fin 11 → ℝ) (i j k : Fin 11) :
    arc x w i j k = arc x w i k j := by unfold arc; rw [cosGap_symm]

private theorem paid_face (p : Rates) (m : Chart) (x : Configuration 11)
    (f : Triangle) (hf : triOK f) :
    (faceValue p m x f).turn = triple x (weight p m) (asFace f) := by
  rcases hf with ⟨hi,hj,hk,ha⟩
  let w := weight p m
  have base : (faceValue p m x f).turn = triple x w (node f.i,node f.j,node f.k) := by
    simp only [faceValue,addThree,edgeValue,triple,arc,w,weight, gamma,xy,cosGap,node,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,mul_comm]
  rw [base]
  change _ = triple x w _
  rcases ha with h | h | h | h | h | h <;> rw [h] <;>
    simp only [triple,arc_symm x w (node f.i) (node f.k) (node f.j),
      arc_symm x w (node f.j) (node f.i) (node f.k),
      arc_symm x w (node f.k) (node f.j) (node f.i)] <;> ring

private def incidentPay (x : Configuration 11) (w : Fin 11 → ℝ)
    (i : Fin 11) (f : Face) : ℝ :=
  if hasVertex f i then arc x w i (others f i).1 (others f i).2 else 0

private theorem triple_as_sum (x : Configuration 11) (w : Fin 11 → ℝ) (f : Face)
    (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) :
    triple x w f = ∑ i, incidentPay x w i f := by
  rcases f with ⟨a,b,c⟩
  obtain ⟨ab,bc,ac⟩ : a ≠ b ∧ b ≠ c ∧ a ≠ c := hf
  have point (i : Fin 11) :
      incidentPay x w i (a,b,c) = (if i=a then arc x w a b c else 0) +
        (if i=b then arc x w b c a else 0) + (if i=c then arc x w c a b else 0) := by
    by_cases ha : i = a
    · subst i; simp [incidentPay,hasVertex,others,ab,ac]
    by_cases hb : i = b
    · subst i; simp [incidentPay,hasVertex,others,ab,ab.symm,bc]
    by_cases hc : i = c
    · subst i; simp [incidentPay,hasVertex,others,ac,ac.symm,bc,bc.symm]
    simp [incidentPay,hasVertex,Ne.symm ha,Ne.symm hb,Ne.symm hc,ha,hb,hc]
  simp only [point,Finset.sum_add_distrib]
  simp [triple]

private theorem flatten (x : Configuration 11) (w : Fin 11 → ℝ) (fs : List Face)
    (hc : ∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2) :
    (fs.map (triple x w)).sum = ∑ i, (fs.map (incidentPay x w i)).sum := by
  induction fs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [triple_as_sum x w a (hc a (by simp)),ih (fun f h => hc f (by simp [h]))]

private theorem one (x : Configuration 11) (w : Fin 11 → ℝ) (i : Fin 11) (fs : List Face) :
    (fs.map (incidentPay x w i)).sum =
      w i * ((fs.filter (fun f => hasVertex f i)).map (fun f =>
        arccos (cosGap x i (others f i).1 (others f i).2))).sum := by
  induction fs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases ha : hasVertex a i <;> simp [incidentPay,ha,arc,mul_add]

private theorem count (p : Rates) (m : Chart) (x : Configuration 11) (hm : legal m) :
    combined m (evaluate p m x) Entry.turn =
      ((m.faces.map asFace).map (triple x (weight p m))).sum := by
  have hn : total m.others (otherValue p x) Entry.turn = 0 := by
    simp [total,otherValue]
  unfold combined
  change total m.faces (faceValue p m x) Entry.turn + total m.others (otherValue p x) Entry.turn = _
  rw [hn,add_zero,List.map_map]
  unfold total
  exact congrArg List.sum (List.map_congr_left (fun f h => paid_face p m x f (hm.2.1 f h)))

private theorem total_price (p : Rates) (m : Chart) (hm : legal m) (x : Configuration 11)
    (hp : physical x (m.faces.map asFace)) :
    combined m (evaluate p m x) Entry.turn = (turnRate p m : ℝ)*(π*10^20) := by
  rw [count p m x hm,flatten _ _ _ hm.2.2.2]
  simp only [one,Turn18.angle_sum_list hp hm.2.2.2 hm.2.2.1]
  have ha : turnRate p m = 4 * ∑ i : Fin 11, p.alpha.getD (label m i.val) 0 := by
    unfold turnRate
    rw [hm.1,List.map_ofFn,Fin.sum_ofFn]; rfl
  rw [ha]
  push_cast
  simp only [weight,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem full_turn (g : ℕ) (hg : g ∈ chosen) (x : Configuration 11)
    (hp : physical x ((chart g).faces.map asFace)) :
    combined (chart g) (evaluate rates (chart g) x) Entry.turn =
      (turnRate rates (chart g) : ℝ)*(π*10^20) :=
  total_price rates _ (legal_charts g hg) x hp
end
end Thomson.Price13.Turns
#print axioms Thomson.Price13.Turns.full_turn
