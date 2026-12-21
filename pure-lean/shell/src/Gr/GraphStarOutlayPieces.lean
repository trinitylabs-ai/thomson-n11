import GraphStarOutlayOrder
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

namespace Spread
def trim : Vec → Vec
  | [] => []
  | (i,z)::xs => if z = 0 then trim xs else (i,z)::trim xs
theorem trim_ok (x : ℕ → ℝ) (v : Vec) :
    Thomson.Radix.value x (trim v) = Thomson.Radix.value x v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨k,z⟩ := t
    by_cases he : z = 0
    · subst z; simp only [trim, if_true, ih, Thomson.Radix.value, Int.cast_zero, zero_mul, zero_add]
    · rw [trim,if_neg he,Thomson.Radix.value,ih,Thomson.Radix.value]
def same : Vec → Vec → Bool
  | [],[] => true
  | (i,a)::v,(j,b)::w => i == j && a == b && same v w
  | _,_ => false
theorem same_ok {v w : Vec} (he : same v w = true) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp [same] at he ⊢
  | cons a v ih =>
    obtain ⟨i,a⟩ := a
    cases w with
    | nil => simp [same] at he
    | cons t w =>
      obtain ⟨j,b⟩ := t
      simp only [same,Bool.and_eq_true,beq_iff_eq] at he
      rw [he.1.1,he.1.2,ih he.2]

def check (d : ℕ) (v : List Arm) (a : Arm) :=
  decide (0<d) && v.all (per d) && per d a &&
    same (trim (complete d v)) (merge d [a])
def priced (v w : List Arm) := ∀ x, Collection.total x v = Collection.total x w
theorem check_ok (d : ℕ) (v : List Arm) (a : Arm) (h : check d v a = true) :
    priced v [a] := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  intro x
  have he := congrArg (Thomson.Radix.value x) (same_ok h.2)
  have ah : [a].all (per d) = true := by simp [h.1.2]
  rw [trim_ok,complete_val _ _ _ h.1.1.2, merge_eval _ _ _ ah] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.1.1.1.ne') he
def slice (xs : List Arm) (a n : ℕ) := (xs.drop a).take n
theorem stitch {xs p q : List Arm} {a m n : ℕ}
    (h : priced (slice xs a m) p) (g : priced (slice xs (a+m) n) q) :
    priced (slice xs a (m+n)) (p ++ q) := by
  intro x
  unfold slice at h g ⊢
  rw [List.take_add, List.drop_drop, append_prices, h x, g x, append_prices]
theorem replaceAll {orig xs ys : List Arm} {d : Packet} {s : Scale} {n : ℕ}
    (len : orig.length = n) (he : priced (slice orig 0 n) xs) (hn : priced xs ys)
    (ok : Balance.settled d s ys) : Balance.settled d s orig := by
  intro p w hp hw hd
  rw [show orig = slice orig 0 n from (by simp [slice,←len]),he,hn]
  exact ok hp hw hd

def short (d : ℕ) (xs : List Arm) := addAll 32 (xs.map fun a => merge d [a])
theorem short_ok (x : ℕ → ℝ) (d : ℕ) (xs : List Arm) (h : xs.all (per d) = true) :
    Thomson.Radix.value x (short d xs) = (d:ℝ)*Collection.total x xs := by
  rw [short,balanced]
  induction xs with
  | nil => simp [Collection.total]
  | cons a w ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hp : [a].all (per d) = true := by simp [h.1]
    rw [List.map_cons,List.map_cons,List.sum_cons,merge_eval _ _ _ hp,ih h.2]
    simp only [Collection.total,add_zero,mul_add]
def contract (d : ℕ) (xs : List Arm) (ys : List Arm) :=
  decide (0<d) && xs.all (per d) && ys.all (per d) &&
  same (trim (short d xs)) (trim (short d ys))
theorem contract_ok (d : ℕ) (v w : List Arm) (h : contract d v w = true) :
    priced v w := by
  simp only [contract,Bool.and_eq_true,decide_eq_true_eq] at h
  intro x
  have he := congrArg (Thomson.Radix.value x) (same_ok h.2)
  rw [trim_ok,trim_ok,short_ok _ _ _ h.1.1.2, short_ok _ _ _ h.1.2] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.1.1.1.ne') he
theorem both {d : Packet} {s : Scale} {v w : List Arm} (a : Balance.settled d s v)
    (b : Balance.settled d s w) : Balance.settled d s (v++w) := by
  intro p n hp hn hd
  rw [append_prices]
  exact add_nonpos (a hp hn hd) (b hp hn hd)
theorem byVec {d : Packet} {s : Scale} {a : Arm} (h : available d s a.2 = true)
    (hs : debit (Tight.refined d s) a.2 ≤ 0) : Balance.settled d s [a] := by
  intro p n hp hn hd
  have hv := (Tight.bound hp hn hd s a.2 h).trans
    (show (debit (Tight.refined d s) a.2:ℝ) ≤ 0 by exact_mod_cast hs)
  have ht := nonpos_of_mul_nonpos_left hv (Nat.cast_pos.mpr s.positive)
  rw [Collection.total,Collection.total,add_zero,Collection.price]
  exact div_nonpos_of_nonpos_of_nonneg ht (by positivity)
end Spread
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Spread.check_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Spread.replaceAll
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Spread.contract_ok
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Spread.byVec
