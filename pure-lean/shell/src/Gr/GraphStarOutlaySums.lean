import GraphStarPacked
import GraphStarOutlayStreams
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

namespace PayRadix
open Thomson.G725.Digits
set_option maxHeartbeats 15000000

/-- The forward map need not be trusted: every lookup checks its inverse.
A missing index gets a private fallback slot. -/
structure Map where
  size : ℕ
  ids : ℕ
  keys : ℕ
  modulus : ℕ
  width : ℕ

def plain : Map := ⟨0,0,0,0,0⟩
def raw (c : Map) (i : ℕ) := (c.keys >>> (40*i)) % 2^40
def address (c : Map) (k : ℕ) : ℕ :=
  if c.size = 0 then k else
    let i := (c.ids >>> (c.width * (k % c.modulus))) % 2^c.width
    if i < c.size ∧ raw c i = k then i else c.size + k
def readAt (c : Map) (x : ℕ → ℝ) (i : ℕ) :=
  x (if i < c.size then raw c i else i - c.size)
theorem undo (c : Map) (x : ℕ → ℝ) (i : ℕ) :
    readAt c x (address c i) = x i := by
  unfold address
  split
  next h => simp [readAt,h]
  next =>
    dsimp only
    split
    next h => simp only [readAt,if_pos h.1,h.2]
    next => simp [readAt]

def row (c : Map) (b : ℕ) : Vec → Thomson.G725.Digits.Sum
  | [] => none
  | a::as => add (prod a.2 (digit b (address c a.1))) (row c b as)
theorem evaluated (c : Map) (x : ℕ → ℝ) (b : ℕ) (v : Vec) :
    Thomson.G725.Digits.Holds (readAt c x) b (row c b v) (Thomson.Radix.value x v) := by
  induction v with
  | nil => exact Thomson.G725.Digits.Holds.zero
  | cons a v ih =>
    obtain ⟨i,z⟩ := a
    rw [row,Thomson.Radix.value,← undo c x i]
    exact Thomson.G725.Digits.Holds.plus (Thomson.G725.Digits.Holds.mul ⟨_,Enc.atom _ (Nat.lt_succ_self _)⟩ _) ih

def bill (c : Map) (b d : ℕ) : List Arm → Thomson.G725.Digits.Sum
  | [] => none
  | a::xs => add (prod (d / a.1 : ℕ) (row c b a.2)) (bill c b d xs)
theorem quoted (c : Map) (x : ℕ → ℝ) (b d : ℕ) (xs : List Arm) (h : xs.all (per d) = true) :
    Thomson.G725.Digits.Holds (readAt c x) b (bill c b d xs) ((d:ℝ)*Collection.total x xs) := by
  induction xs with
  | nil => simpa only [Collection.total,mul_zero,bill] using
      (Thomson.G725.Digits.Holds.zero (x:=readAt c x) (b:=b))
  | cons a xs ih =>
    obtain ⟨m,v⟩ := a
    simp only [List.all_cons,Bool.and_eq_true] at h
    have div : ((↑(d/m:ℕ):ℤ):ℝ) * Thomson.Radix.value x v =
        d * Collection.price x (m,v) := by
      have h1 : [(m,v)].all (per d) = true := by simp [h.1]
      have hs := merge_eval x d [(m,v)] h1
      rw [merge,join_eval,value_scale,merge,Thomson.Radix.value,add_zero,
        Collection.total,Collection.total,add_zero] at hs
      exact hs
    rw [bill,Collection.total,mul_add,← div]
    exact Thomson.G725.Digits.Holds.plus ((evaluated c x b v).mul _) (ih h.2)
def exchange (c : Map) (b d : ℕ) (xs : List Arm) (v : Vec) :=
  xs.all (per d) && Thomson.G725.Digits.same b (bill c b d xs) (row c b v)
theorem exchange_ok (c : Map) (b d : ℕ) (xs : List Arm) (v : Vec)
    (h : exchange c b d xs v = true) (x : ℕ → ℝ) :
    (d:ℝ)*Collection.total x xs = Thomson.Radix.value x v := by
  rw [exchange,Bool.and_eq_true] at h
  exact (quoted c x b d xs h.1).eq (evaluated c x b v) h.2
def compact (c : Map) (b d : ℕ) (xs : List Arm) (a : Arm) :=
  decide (0<d) && xs.all (per d) && per d a &&
    Thomson.G725.Digits.same b (bill c b d xs) (bill c b d [a])
theorem compact_ok (c : Map) (b d : ℕ) (xs : List Arm) (a : Arm)
    (h : compact c b d xs a = true) : Spread.priced xs [a] := by
  simp only [compact,Bool.and_eq_true,decide_eq_true_eq] at h
  intro x
  have ha : [a].all (per d) = true := by simp [h.1.2]
  have e := (quoted c x b d xs h.1.1.2).eq (quoted c x b d [a] ha) h.2
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.1.1.1.ne') e

open Average
def muCheck (d : ℕ) (xs : List Arm) (q w : ℕ) (v : Vec) :=
  decide (0<d ∧ 0<w) && exchange plain (2^2752) d xs v &&
  decide (40596450508191 * Average.mass v * w ≤ d*q*(55*1000000000000))
theorem muSound {p : Config} (hp : physical p Face725) (he : energy p ≤ comparisonU)
    {d q w : ℕ} {xs : List Arm} {v : Vec} (hc : muCheck d xs q w v = true) :
    Collection.total (μ p) xs ≤ (q:ℝ)/w := by
  simp only [muCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hd,hw⟩,hv⟩,hk⟩ := hc
  have hm := control hp he v
  rw [← exchange_ok _ _ _ _ _ hv] at hm
  have up : comparisonU ≤ (40596450508191:ℝ)/1000000000000 := by norm_num [comparisonU]
  have hs := hm.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
  have limit : 40596450508191 * (Average.mass v:ℝ) * w ≤
      (d:ℝ) * q * (55 * 1000000000000) := by exact_mod_cast hk
  refine (le_div_iff₀ (by exact_mod_cast hw : (0:ℝ)<w)).mpr ?_
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ)<d)
  linarith only [limit,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) w)]
end PayRadix
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.PayRadix.muSound
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.PayRadix.compact_ok
