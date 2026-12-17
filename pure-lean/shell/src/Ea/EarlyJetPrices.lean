import EarlyJetBook
namespace Thomson.EarlyJet.Packed
open Packet Finset
set_option maxHeartbeats 1000000

theorem zip_sum {α β : Type} (f : α → β → ℤ) (x : C → α)
    (l : List β) (hl : l.length = 19) (d : β) :
    (List.zipWith f (List.ofFn x) l).sum =
      ∑ i, f (x i) (l.getD i.val d) := by
  have he : List.zipWith f (List.ofFn x) l =
      List.ofFn (fun i => f (x i) (l.getD i.val d)) := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hi'
      simp only [List.length_ofFn] at hi'
      have hi'' : i < l.length := by rw [hl]; exact hi'
      simp only [List.getElem_zipWith,List.getElem_ofFn, Fin.val_mk, Option.getD_some,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'']
  rw [he, List.sum_ofFn]

theorem map_sum {α : Type} {n : ℕ} (f : α → ℤ) (l : List α)
    (hl : l.length = n) (d : α) :
    (l.map f).sum = ∑ i : Fin n, f (l.getD i.val d) := by
  have he : l.map f = List.ofFn (fun i : Fin n => f (l.getD i.val d)) := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hi'
      simp only [List.length_ofFn] at hi'
      have hi'' : i < l.length := by rw [hl]; exact hi'
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'']
  rw [he, List.sum_ofFn]

theorem prices (p : C) (l : List (List ℤ)) (hl : valid l = true) :
    tableTax p l =
    ∑ i, ∑ j, entryTax (weight p) (weight i) (weight j) (entry l i j) := by
  have h : l.length = 19 := eq_of_beq (Bool.and_eq_true_iff.mp hl).1
  unfold tableTax
  rw [zip_sum _ _ _ h []]
  refine sum_congr rfl ?_
  intro i _
  have hm : (l.getD i.val []).length = 19 := eq_of_beq (Bool.and_eq_true_iff.mp (listed hl i)).1
  exact zip_sum _ _ _ hm 0

def Q1 (p : C) := send (fun e => lineEntry e p)
def Q2 (p q : C) := send (fun e => quadM e sites p q)
def Q3 (p q r : C) := send (fun e => cubicM e sites p q r)
def fee (p q r : C) := entryTax (weight p) (weight q) (weight r) (Q3 p q r)

theorem price1 (h : Register) : (∑ p, Q1 p ^ 2) * 10^18 ≤ 216^2*scale^4 := by
  have hh := lin.2.2
  have hl : g1data.length = 19 := eq_of_beq (Bool.and_eq_true_iff.mp lin.1).1
  rw [map_sum _ _ hl 0] at hh
  change (∑ p, item g1data p ^ 2) * 10^18 ≤ 216^2*scale^4 at hh
  rw [lineEq h] at hh
  exact hh

theorem price2 (h : Register) (p : C) :
    (∀ q, Q2 p q = Q2 q p) ∧
    (Q2 p p - ∑ q, if p=q then 0 else |Q2 p q|) * Ω ≥ weight p * (2 * scale^4) := by
  have hx : el = Q2 := quadEq h
  have hh := row p
  rw [hx] at hh
  simpa only [isum,List.sum_ofFn, Int.natCast_natAbs] using hh

def Licensed (p : C) (l : List (List ℤ)) :=
  valid l = true ∧ flat l = send (cubic sites p) ∧ tableTax p l = taxes.getD p.val 0

theorem price3 (h : Register) (h3 : ∀ p : C, ∃ l, Licensed p l) :
    (∑ p, ∑ q, ∑ r, fee p q r) ≤ 361*m := by
  have he : (∑ p, ∑ q, ∑ r, fee p q r) = taxes.sum := by
    have hh := map_sum id taxes (show taxes.length = 19 by decide +kernel) 0
    simp only [List.map_id_fun, id_eq] at hh
    rw [hh]
    refine sum_congr rfl ?_
    intro p _
    obtain ⟨l,hl,hm,hv⟩ := h3 p
    rw [← hv,prices _ _ hl,cubEq h p l hl hm]
    rfl
  rw [he]
  exact tax.1

end Thomson.EarlyJet.Packed
