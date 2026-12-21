import GraphStarMat
import GraphStarSquares
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Graph18 CorridorQ
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9800000
set_option Elab.async false


open Thomson.Label725 Thomson.Label725.IntTrace
open Thomson.G725
namespace Plate
theorem view (x : ℕ → ℝ) (v : Vec) : Digits.val x v = Thomson.Radix.value x v := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    obtain ⟨a,b⟩ := t
    rw [Digits.val,Thomson.Radix.value,ih]

theorem spelled (c : Digits.Code) (x : ℕ → ℝ) (b : ℕ) (v : Vec) :
    Digits.Holds (c.arg x) b (Digits.line c b v) (Thomson.Radix.value x v) := by
  rw [← view]
  exact Digits.line_ok x c b v

theorem flip {A : Kernel} (h : Columns A) (i j : ℕ) : A i j = A j i := by
  induction h with
  | vec => exact mul_comm _ _
  | plus _ _ a b => exact congrArg₂ (· + ·) a b
  | times _ _ a => exact congrArg (_ * ·) a

def rate (g : GlobalGram.Block) (i j : ℕ) : ℤ :=
  if i=j then (GlobalGram.read g i j + g.reserve) * Svec.K
  else GlobalGram.read g i j * Svec.R

theorem swap (g : GlobalGram.Block) (i j : ℕ) : rate g i j = rate g j i := by
  unfold rate GlobalGram.read
  by_cases h : i=j
  · subst j; rfl
  · simp only [if_neg h,if_neg (Ne.symm h),max_comm i j,min_comm i j]

theorem matchCoef (g : GlobalGram.Block) (i j : Fin g.n) :
    coeff (readGlobal g).A (readGlobal g).d i j = rate g i.val j.val := by
  simp only [rate, coeff, readGlobal, GlobalGram.A, Fin.ext_iff, Int.ofNat_eq_natCast]

theorem ranged (l : ℕ) (f : Fin l → ℝ) (g : ℕ → ℝ)
    (h : ∀ i, f i = g i.val) :
    ((List.finRange l).map f).sum = Digits.total l g := by
  have e : (List.finRange l).map Fin.val = List.range l := by
    apply List.ext_getElem
    · simp
    intro i hi he
    simp
  rw [Digits.total,← e,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i _ => h i))

theorem block (x : ℕ → ℝ) (g : GlobalGram.Block) (f : ℕ → ℕ → Vec) :
    Thomson.Radix.value x (blockVec (readGlobal g) f) =
    Digits.grid g.n (fun i j => (rate g i j:ℝ) * Thomson.Radix.value x (f i j)) := by
  unfold blockVec Digits.grid
  rw [vector_sum]
  apply ranged
  intro i
  rw [vector_sum]
  apply ranged
  intro j
  rw [scaleRead,matchCoef]

def enc (g : GlobalGram.Block) (ys : ℕ → ℕ → Digits.Sum) := Digits.mat g.n (rate g) ys
theorem mat_ok {x u : ℕ → ℝ} {b : ℕ} (g : GlobalGram.Block) (f : ℕ → ℕ → Vec)
    (h : Columns (fun i j => Thomson.Radix.value x (f i j)))
    (ys : ℕ → ℕ → Digits.Sum)
    (hy : ∀ i j, j ≤ i → i < g.n → Digits.Holds u b (ys i j) (Thomson.Radix.value x (f i j))) :
    Digits.Holds u b (enc g ys) (Thomson.Radix.value x (blockVec (readGlobal g) f)) := by
  rw [block]
  exact Digits.square _ _ _ _ (fun i j _ _ => swap g i j) (fun i j _ _ => flip h i j) hy

theorem replay {x : ℕ → ℝ} (c : Digits.Code) (b : ℕ) (g : GlobalGram.Block) (f : ℕ → ℕ → Vec)
    (h : Columns (fun i j => Thomson.Radix.value x (f i j)))
    (ys : ℕ → ℕ → Digits.Sum)
    (hy : ∀ i j, j ≤ i → i < g.n → Digits.Holds (c.arg x) b (ys i j) (Thomson.Radix.value x (f i j)))
    (v : Vec) (hc : Digits.same b (enc g ys) (Digits.line c b v) = true) :
    Thomson.Radix.value x (blockVec (readGlobal g) f) = Thomson.Radix.value x v :=
  (mat_ok g f h ys hy).eq (spelled c x b v) hc

end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.replay
