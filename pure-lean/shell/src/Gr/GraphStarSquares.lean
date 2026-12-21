import GraphStarSnap
import GraphStarBalances

-- begin GraphStarTraces
section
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

open Thomson.Label725.IntTrace Thomson.Label725
open G725Local
structure PanelGrid where
  m : ℕ
  A : Fin m → Fin m → ℤ
  d : ℤ

def readLocal (f : Codec) (r : ℕ) : PanelGrid :=
  match f with
  | .grid => ⟨Grid.n r,Grid.A r, Grid.d r⟩
  | .full => ⟨FullGrid.n r,FullGrid.A r,FullGrid.d r⟩
  | .window => ⟨Window.n r,Window.A r,Window.d r⟩

def readGlobal (b : GlobalGram.Block) : PanelGrid :=
  ⟨b.n,GlobalGram.A b,Int.ofNat b.reserve⟩

theorem certLocal {f : Codec} {r : ℕ} (h : good f r) :
    Good (readLocal f r).A (readLocal f r).d := by
  cases f with
  | grid => exact unpad (Grid.zeros r) (Grid.A r) (Grid.d r) h
  | full => exact unpad (FullGrid.zeros r) (FullGrid.A r) (FullGrid.d r) h
  | window => exact unpad (Window.zeros r) (Window.A r) (Window.d r) h

theorem certGlobal {b : GlobalGram.Block} (h : GlobalGram.check b = true) :
    Good (readGlobal b).A (readGlobal b).d := GlobalGram.sound b h

def scaleVec (a : ℤ) (xs : Vec) := xs.map (fun u => (u.1,a*u.2))
theorem scaleRead (x : ℕ → ℝ) (a : ℤ) (xs : Vec) :
    Thomson.Radix.value x (scaleVec a xs) = (a:ℝ)*Thomson.Radix.value x xs := by
  induction xs with
  | nil => simp [scaleVec,Thomson.Radix.value]
  | cons u xs ih =>
    obtain ⟨j,c⟩ := u
    change Thomson.Radix.value x ((j,a*c)::scaleVec a xs) = _
    rw [Thomson.Radix.value,Thomson.Radix.value,ih,Int.cast_mul]
    ring

def blockVec (b : PanelGrid) (f : ℕ → ℕ → Vec) :=
    (List.finRange b.m).flatMap fun i => (List.finRange b.m).flatMap fun j =>
       scaleVec (coeff b.A b.d i j) (f i.val j.val)

theorem block_read (x : ℕ → ℝ) (b : PanelGrid) (f : ℕ → ℕ → Vec)
    (g : Good b.A b.d) (h : Columns (fun i j => Thomson.Radix.value x (f i j))) :
    0 ≤ Thomson.Radix.value x (blockVec b f) := by
  unfold blockVec
  rw [vector_sum]
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,vector_sum,scaleRead]
  exact Thomson.Label725.IntTrace.positive g h

def contract (b : PanelGrid) (f : ℕ → ℕ → Vec) (v D : ℕ) : Arm :=
  (D,scaleVec v (blockVec b f))

theorem contracted (x : ℕ → ℝ) (b : PanelGrid) (f : ℕ → ℕ → Vec) (v D : ℕ)
    (g : Good b.A b.d) (h : Columns (fun i j => Thomson.Radix.value x (f i j))) :
    0 ≤ Thomson.Radix.Collection.price x (contract b f v D) := by
  rw [contract,Thomson.Radix.Collection.price]
  dsimp only
  rw [scaleRead,Int.cast_natCast]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (block_read x b f g h)) (Nat.cast_nonneg _)
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.certLocal
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.certGlobal
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.contracted
end

-- begin GraphStarHankel
section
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

open Thomson.Label725
def varChord (i j : Vertex) (k : ℕ) := if k = 1 then 0 else pairSlot i j k

theorem valChord {x : ℕ → ℝ} {p : Config} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) {i j : Vertex} (lt : i < j) (k : ℕ) (hk : k < 10) :
    x (varChord i j k) = W p i j ^ k / W p i j := by
  unfold varChord
  by_cases h : k = 1
  · simp [h,one,(normalized hp lt.ne).1.ne']
  · rw [if_neg h,hx i j lt k hk h]

def offsetH (inv : Bool) : ℕ := if inv then 0 else 1
def vectorH (i j : Vertex) (inv : Bool) (r t : ℕ) : Vec :=
    [(varChord i j (min r 4 + min t 4 + offsetH inv), 1)]

def vectorL (i j : Vertex) (inv : Bool) (l h q : ℤ) (r t : ℕ) : Vec :=
    let k := min r 3 + min t 3 + offsetH inv
    [(varChord i j k,-l*h), (varChord i j (k+1),q*(l+h)),(varChord i j (k+2),-q*q)]

theorem hcol {x : ℕ → ℝ} {p : Config} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) {i j : Vertex} (lt : i < j) (inv : Bool) :
    Columns (fun u v => Thomson.Radix.value x (vectorH i j inv u v)) := by
  have hw := (normalized hp lt.ne).1
  refine ((Columns.vec (fun u => W p i j ^ min u 4)).times
    (div_nonneg (pow_nonneg hw.le (offsetH inv)) hw.le)).transport ?_
  intro u v
  have ho : offsetH inv ≤ 1 := by cases inv <;> decide
  rw [vectorH,Thomson.Radix.value,valChord hp hx one lt _ (by omega),
    Thomson.Radix.value,pow_add,pow_add]
  push_cast
  ring

theorem lcol {x : ℕ → ℝ} {p : Config} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) {i j : Vertex} (lt : i < j) (inv : Bool) (l h q : ℤ)
    (hl : (l:ℝ) ≤ q * W p i j) (hu : (q:ℝ)*W p i j ≤ h) :
    Columns (fun u v => Thomson.Radix.value x (vectorL i j inv l h q u v)) := by
  have hw := (normalized hp lt.ne).1
  refine ((Columns.vec (fun u => W p i j ^ min u 3)).times
    (mul_nonneg (div_nonneg (pow_nonneg hw.le (offsetH inv)) hw.le)
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)))).transport ?_
  intro u v
  have ho : offsetH inv ≤ 1 := by cases inv <;> decide
  simp only [vectorL,Thomson.Radix.value]
  rw [valChord hp hx one lt _ (by omega),valChord hp hx one lt _ (by omega),
      valChord hp hx one lt _ (by omega)]
  simp only [pow_add]
  push_cast
  ring

def windowOk (d : Packet) (a b : Fact) (l h L H : ℤ) : Bool :=
  ChordPrice.tagged a b l h && decide (0 < l ∧ l < h ∧ a ∈ d.domain ∧ b ∈ d.domain ∧ L ≤ l ∧ h ≤ H)

theorem windowCols {x : ℕ → ℝ} {p : Config} (hp : physical p Face725) (hx : rooted p x)
    (one : x 0 = 1) {d : Packet} (hd : Supports p d.domain)
    {a b : Fact} {l h L H : ℤ} (ok : windowOk d a b l h L H = true) (inv : Bool) :
    Columns (fun u v => Thomson.Radix.value x (vectorL a.i a.j inv L H Laurent725.Q u v)) := by
  rw [windowOk,Bool.and_eq_true] at ok
  obtain ⟨hl,hh,ha,hb,hL,hH⟩ := of_decide_eq_true ok.2
  have ht := ChordPrice.endpoints ok.1 hl hh hp.1 (hd a ha) (hd b hb)
  exact lcol hp hx one (of_decide_eq_true ok.1).2.2.1 inv L H _
    (le_trans (by exact_mod_cast hL) ht.1) (le_trans ht.2 (by exact_mod_cast hH))
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.hcol
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.windowCols
end
