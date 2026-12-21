import GraphStarMintFast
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

open Thomson.G725
namespace Plate
open Trio (Series Deg)
abbrev Book := List (List (List ℤ))
def look (t : Book) (i j k : ℕ) : Digits.Sum :=
  ⟨(((t.getD i []).getD j []).getD k 0),2^30⟩
def fitsWord (u : Series) (c : Digits.Code) (b : ℕ) (t : Book) (i j k : ℕ) :=
  fits (tabBasis c b u (i,j,k)) (look t i j k)
def fitsStripe (u : Series) (c : Digits.Code) (b : ℕ) (t : Book) (n i j : ℕ) :=
  (List.range (n+1-i-j)).all (fitsWord u c b t i j)
def fitsPlane (u : Series) (c : Digits.Code) (b : ℕ) (t : Book) (n i : ℕ) :=
  (List.range (n+1-i)).all (fitsStripe u c b t n i)
def fitsBook (u : Series) (c : Digits.Code) (b : ℕ) (t : Book) (n : ℕ) :=
  (List.range (n+1)).all (fitsPlane u c b t n)
theorem rowInc {f : ℕ → Bool} (i : ℕ) (h : (List.range i).all f = true) (hi : f i = true) :
    (List.range (i+1)).all f = true := by
  simp only [List.range_succ,List.all_append,List.all_cons,h,hi,List.all_nil,Bool.and_true]
def card (u : Series) (c : Digits.Code) (b : ℕ) (t : Book) (n : ℕ) (d : Deg) :=
  let (i,j,k) := d
  if i+j+k ≤ n then look t i j k else tabBasis c b u d
theorem cardOK {u : Series} {c : Digits.Code} {b : ℕ} {t : Book} {n : ℕ}
    (ok : fitsBook u c b t n = true) (x : ℕ → ℝ) (d : Deg) :
    Digits.Holds (c.arg x) b (card u c b t n d) (atNode x u d) := by
  obtain ⟨i,j,k⟩ := d
  simp only [card]
  split
  next h =>
    apply fit (tabProof x c b u (i,j,k))
    have hp : fitsPlane u c b t n i = true :=
      List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
    have hs : fitsStripe u c b t n i j = true :=
      List.all_eq_true.mp hp j (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp hs k (List.mem_range.mpr (by omega))
  next => exact tabProof x c b u (i,j,k)

def indexed (j : ℕ) (w : Window) (t : Book) (n i k : ℕ) :=
  fits (apply2 (card (Trio.coefficient (Global.fam j)) w.loan w.b t n)
      (Trio.get j i) (Trio.get j k)) (w.ys i k)
def indexedRow (j : ℕ) (w : Window) (t : Book) (n i : ℕ) :=
  (List.range (i+1)).all (indexed j w t n i)
theorem indexedProof {j : ℕ} {w : Window} {t : Book} {n : ℕ}
    (hj : j ∈ Trio.indices)
    (book : fitsBook (Trio.coefficient (Global.fam j)) w.loan w.b t n = true)
    (ok : (List.range w.count).all (indexedRow j w t n) = true) : Sound j w := by
  intro x i k hk hi
  have h : indexedRow j w t n i = true :=
    List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  have h' : indexed j w t n i k = true :=
    List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [basis,if_pos hj]
  exact fit (apply2_ok (x := x) (y := w.loan.arg x) (b := w.b)
    (card (Trio.coefficient (Global.fam j)) w.loan w.b t n)
    (Trio.coefficient (Global.fam j)) (Trio.get j i) (Trio.get j k)
    (cardOK book x)) h'
end Plate
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Plate.indexedProof
