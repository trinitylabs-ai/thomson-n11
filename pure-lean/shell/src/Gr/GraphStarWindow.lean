import GraphStarPlates
import GraphStarReceipt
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

open Thomson.G725 Thomson.Label725
namespace Plate
def basis (j : ℕ) : ℕ → ℕ → Vec :=
  if j ∈ Trio.indices then (fun i k => Trio.recordT (Trio.both (Global.fam j) (Trio.get j) i k))
  else Harm.kernel (j-7) (9-(j-7))
def gridVec (j : ℕ) : ℕ → ℕ → Vec :=
  if j ∈ Trio.indices then Trio.cellT j else Harm.kernel (j-7) (9-(j-7))
theorem sameBasis (x : ℕ → ℝ) (j i k : ℕ) :
    Thomson.Radix.value x (gridVec j i k) = Thomson.Radix.value x (basis j i k) := by
  by_cases h : j ∈ Trio.indices
  · simp only [basis,gridVec,if_pos h,Trio.cellT,one_val]
  · simp only [basis,gridVec,if_neg h]
def allowed (j : ℕ) := j ∈ Trio.indices ∨ (j-7 < 8 ∧ 7 ≤ j)
instance (j : ℕ) : Decidable (allowed j) := by unfold allowed; infer_instance
theorem pos {p : Config} (hp : physical p Face725) (j : ℕ) (h : allowed j) :
    Columns (fun i k => Thomson.Radix.value (Four.sample p) (gridVec j i k)) := by
  unfold gridVec
  split
  next he => exact Trio.cellTCol hp _ he
  next he =>
    obtain ⟨a,c⟩ := Or.resolve_left h he
    exact Harm.okBV hp _ _ (by omega) (Foreign.valid _ a)

def compact (j : ℕ) (v : Vec) (n : ℕ) : Arm :=
  if allowed j then
    (if j ∈ Trio.indices then 32000000*blockUnit else 180*2^36*blockUnit,scaleVec n v)
  else (1,[])
theorem money {p : Config} (hp : physical p Face725)
    (c : Digits.Code) (b : ℕ) (j : ℕ) (g : GlobalGram.Block) (n : ℕ)
    (ys : ℕ → ℕ → Digits.Sum) (v : Vec)
    (hy : allowed j → ∀ i k, k ≤ i → i < g.n →
      Digits.Holds (c.arg (Four.sample p)) b (ys i k) (Thomson.Radix.value (Four.sample p) (basis j i k)))
    (hc : allowed j → Digits.same b (enc g ys) (Digits.line c b v) = true) :
    Thomson.Radix.Collection.price (Four.sample p) (Foreign.forThree j g n) =
      Thomson.Radix.Collection.price (Four.sample p) (compact j v n) := by
  by_cases h : allowed j
  · have e := replay c b g _ (pos hp j h) ys
      (fun i k a d => by rw [sameBasis]; exact hy h i k a d) v (hc h)
    unfold gridVec at e
    by_cases ht : j ∈ Trio.indices
    · simp only [if_pos ht] at e
      simp only [Foreign.forThree,compact,if_pos h,if_pos ht,Trio.coneT,contract,
        Thomson.Radix.Collection.price,scaleRead,e]
    · have ha := Or.resolve_left h ht
      simp only [if_neg ht] at e
      simp only [Foreign.forThree,compact,if_pos h,if_neg ht,if_pos ha,contract,
        Thomson.Radix.Collection.price,scaleRead,e]
  · have a : j ∉ Trio.indices := fun z => h (.inl z)
    have d : ¬ (j-7 < 8 ∧ 7 ≤ j) := fun z => h (.inr z)
    simp only [compact,Foreign.forThree,if_neg h,if_neg a,if_neg d]

structure Window where
  loan : Digits.Code
  b : ℕ
  count : ℕ
  ys : ℕ → ℕ → Digits.Sum
def Sound (j : ℕ) (w : Window) := ∀ (x : ℕ → ℝ) i k, k ≤ i → i < w.count →
    Digits.Holds (w.loan.arg x) w.b (w.ys i k) (Thomson.Radix.value x (basis j i k))
def small (j : ℕ) (w : Window) (g : GlobalGram.Block) (v : Vec) :=
  if allowed j then decide (g.n ≤ w.count) && Digits.same w.b (enc g w.ys) (Digits.line w.loan w.b v)
  else true
theorem exchange {p : Config} (hp : physical p Face725)
    {j : ℕ} {w : Window} (hw : Sound j w) {g : GlobalGram.Block} {v : Vec} (n : ℕ)
    (hc : small j w g v = true) :
    Thomson.Radix.Collection.price (Four.sample p) (Foreign.forThree j g n) =
      Thomson.Radix.Collection.price (Four.sample p) (compact j v n) := by
  refine money hp w.loan w.b j g n w.ys v ?_ ?_
  · intro ha i k a d
    rw [small,if_pos ha,Bool.and_eq_true] at hc
    exact hw _ i k a (d.trans_le (of_decide_eq_true hc.1))
  · intro ha
    rw [small,if_pos ha,Bool.and_eq_true] at hc
    exact hc.2
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.exchange
