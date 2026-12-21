import GraphStarSettlement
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

open Thomson.Label725
namespace Tight

def fine : ℕ := 4722366482869645213696000000000000000000

def edge (d : Packet) (i j : Vertex) : ℕ :=
  max (endpointN i j 1 d.domain).natAbs (endpointN i j (-1) d.domain).natAbs

theorem safe {p : Config} {d : Packet} (hp : physical p Face725)
    (hd : Supports p d.domain) (i j : Vertex) :
    |dot (p i) (p j)| * fine ≤ (edge d i j : ℝ) := by
  have h := Physical725.within hp.1 hd i j
  unfold lo hi at h
  have a : |(endpointN i j 1 d.domain:ℝ)| ≤ (edge d i j:ℝ) := by
    rw [edge,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have b : |(endpointN i j (-1) d.domain:ℝ)| ≤ (edge d i j:ℝ) := by
    rw [edge,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  rw [endpointN_ok] at a b
  have nn : (0:ℝ) ≤ scaleN := by norm_num [scaleN]
  have eq : (fine:ℝ) = scaleN := by norm_num [fine,scaleN]
  rw [eq,mul_comm,show (scaleN:ℝ) * |dot (p i) (p j)| = |(scaleN:ℝ) * dot (p i) (p j)| by rw [abs_mul,abs_of_nonneg nn]]
  refine abs_le.mpr ⟨(abs_le.mp a).1.trans (mul_le_mul_of_nonneg_left h.1 nn), ?_⟩
  refine (mul_le_mul_of_nonneg_left h.2 nn).trans ?_
  rw [mul_neg]
  exact neg_le.mp (abs_le.mp b).1

def unitFactor (d : Packet) (v : Factor) :=
  match v with
  | ⟨.site i, .site j, 1⟩ => edge d i j
  | _ => fine

theorem unit_ok {p : Config} {d : Packet} {n : ℕ → Dir} (hp : physical p Face725)
    (hn : fit p n) (hd : Supports p d.domain) (v : Factor) :
    |dot (point p n v.a) (point p n v.b) ^ v.power| * fine ≤ (unitFactor d v:ℝ) := by
  have u : |dot (point p n v.a) (point p n v.b) ^ v.power| ≤ 1 := by
    simpa [monomial] using bounded_monomial hp hn [v]
  have t := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) fine) u
  unfold unitFactor
  split
  · simpa [point] using safe hp hd _ _
  · exact t

def up (a b : ℕ) := a*b / fine + 1
theorem up_ok (a b : ℕ) : (a:ℝ)*b ≤ (up a b:ℝ) * fine := by
  have v : 0 < fine := by decide
  have h : a*b < up a b * fine := (Nat.div_lt_iff_lt_mul v).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

def bill (d : Packet) (w : ℕ) : List Factor → ℕ
 | [] => w
 | v::vs => up (unitFactor d v) (bill d w vs)
theorem bill_ok {p : Config} {d : Packet} {n : ℕ → Dir} (hp : physical p Face725)
    (hn : fit p n) (hd : Supports p d.domain) (w : ℕ) (v : List Factor) :
    |monomial p n v| * w ≤ (bill d w v:ℝ) := by
  induction v with
  | nil => simp [monomial,bill]
  | cons v vs ih =>
    rw [monomial,abs_mul,bill]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<fine by norm_num [fine])
    have h := mul_le_mul (unit_ok hp hn hd v) ih (by positivity) (by positivity)
    apply le_trans _ (up_ok _ _)
    convert h using 1
    ring

def sharp (d : Packet) (t : Scale) (j : ℕ) :=
  match t.coord j with
  | .bounded v => bill d t.width v
  | _ => t.magnitude j
theorem sharper {p : Config} {d : Packet} {n : ℕ → Dir} (hp : physical p Face725)
    (hn : fit p n) (hd : Supports p d.domain) (t : Scale) (j : ℕ)
    (h : (t.coord j).ok d.domain t.width (t.magnitude j) = true) :
    |(t.coord j).atPoint p n| * t.width ≤ (sharp d t j:ℝ) := by
  have hh := (t.coord j).sound hp hn hd h
  unfold sharp
  cases he : t.coord j with
  | bounded v => exact bill_ok hp hn hd _ v
  | chord => rw [he] at hh; exact hh

def refined (d : Packet) (t : Scale) := {t with magnitude := sharp d t}

theorem bound {p : Config} {d : Packet} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (t : Scale) (v : Vec) (hv : available d t v = true) :
    Thomson.Radix.value (applySlot t p n) v * (t.width:ℝ) ≤ (debit (refined d t) v:ℝ) := by
  induction v with
  | nil => simp [Thomson.Radix.value,debit]
  | cons a v ih =>
    obtain ⟨j,c⟩ := a
    cases j with
    | zero =>
      rw [Thomson.Radix.value,applySlot,mul_one,add_mul,debit,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      exact add_le_add le_rfl (ih hv)
    | succ j =>
      rw [available,Bool.and_eq_true] at hv
      have hs := sharper hp hn hd t j hv.1
      have h := mul_le_mul_of_nonneg_left hs (abs_nonneg (c:ℝ))
      rw [Thomson.Radix.value,applySlot,add_mul,debit,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,Int.cast_abs]
      refine add_le_add ?_ (ih hv.2)
      rw [←mul_assoc,←abs_mul] at h
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans h

def pass (d : Packet) (t : Scale) (den : ℕ) (rows : List Arm) : Bool :=
  let v := complete den rows
  decide (0 < den) && rows.all (per den) && available d t v && decide (debit (refined d t) v ≤ 0)

theorem ok {p : Config} {d : Packet} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (t : Scale) {den : ℕ} {rows : List Arm} (h : pass d t den rows = true) :
    Collection.total (applySlot t p n) rows ≤ 0 := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := bound hp hn hd t (complete den rows) h.1.2
  rw [complete_val _ _ _ h.1.1.2] at e
  have h0 := e.trans (show (debit (refined d t) (complete den rows):ℝ) ≤ 0 by exact_mod_cast h.2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h.1.1.1 : (0:ℝ) < den)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr t.positive : (0:ℝ) < t.width)
  rw [mul_zero,zero_mul]
  exact h0
end Tight
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Tight.ok
