import GraphStarBook
import GraphStarSpan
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

open Thomson.R731.Sq.Cold725

/- The folded PSD columns are evaluated directly in the ledger. Only the
   cold contribution goes through the original scheme, once. -/
def principal {i : ℕ} (t : Tables i) (a : ℕ) (b : ℕ) : Terms t :=
  ⟨⟨fun _ => 0, fun _ => le_rfl, []⟩, [], fun _ _ _ _ _ => 0,
    fun _ => 0, fun _ => le_rfl, (a:ℝ) / b, by positivity⟩

theorem principal_val {i : ℕ} (t : Tables i) (a b : ℕ) (d : Packet)
    (p : Config) (n : ℕ → Dir) (q : ℝ) :
    fullTerm d p n (principal t a b) q =
      ((a:ℝ) / b) * Star.rawPrice p t.soc q := by
  simp [principal,fullTerm,accounted,Global.sum]

def prefixPlan {i : ℕ} (t : Tables i) (r : Array725.Line) (D : ℕ)
    (changes : List Conversion) (extra : List Arm) : Plan :=
  let d := source r.k
  payPlan i d (localScale d r) D changes (localList d r t.e ++ extra)

def Quoted {i : ℕ} (t : Tables i) (r : Array725.Line) (a b : ℕ) (extra : List Arm) : Prop :=
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU → Supports p (source r.k).domain →
  ∀ n, fit p n → let x := applySlot (routed (localScale (source r.k) r)) p n
                 rooted p x → ((a:ℝ)/b)*Star.rawPrice p t.soc (unmarked p) ≤
                   Collection.total x extra

theorem prefixCost {i : ℕ} (t : Tables i) {r : Array725.Line} (hr : r ∈ Array725.data)
    (hk : r.k < 76) (D : ℕ) (changes : List Conversion) {extra : List Arm}
    {a b : ℕ} (hc : Quoted t r a b extra) :
    ∀ t' : Tables i, Costed (source r.k) t' (prefixPlan t r D changes extra) := by
  intro t'
  rw [singleTable t' t]
  have hs := everyLine r hr
  unfold checkPage at hs
  refine liftedPlan _ hs (allKeys hk) D changes (localList (source r.k) r t.e ++ extra) t ?_
  intro p hp he hd n hn
  have hx := rooted_slots (ready_sound hp n hs) (allKeys hk)
  refine ⟨principal t a b, ?_⟩
  rw [principal_val,append_prices]
  exact (hc p hp he hd n hn hx).trans (le_add_of_nonneg_left (localListPos hp hn hd hx r t.e t.he))

def netOK (g : SheetWave76725.CheckedGroup) (i : ℕ) (r : Array725.Line) (w : Coef)
    (a : Plan) : Bool :=
  let z := a.write g i
  testAll (source r.k) z.scale z.denominator
    (constArm w :: (quotes (source r.k).domain r.ps ++ z.costs ++ z.angles ++ z.target))

theorem finalRow (g : SheetWave76725.CheckedGroup) (hg : g ∈ SheetWave76725.checked)
    (i : ℕ) (t : Tables i) {r : Array725.Line} (hr : r ∈ Array725.data)
    (kr : r.k = g.key) (ir : r.i = i) {w : Coef} (hw : table[i]? = some w)
    (D : ℕ) (changes : List Conversion) {extra : List Arm}
    {a b : ℕ} (hc : Quoted t r a b extra)
    (ok : netOK g i r w (prefixPlan t r D changes extra) = true) :
    ∃ v : Plan, Checked g i v ∧ ∀ t' : Tables i, Costed (source g.key) t' v := by
  refine ⟨prefixPlan t r D changes extra, ?_, ?_⟩
  · intro r' hr' w' hw'
    have er := Option.some.inj (hr'.symm.trans (chordAt hr ir))
    have ew := Option.some.inj (hw'.symm.trans hw)
    subst r' w'
    rw [← kr,accepts,Bool.and_eq_true]
    exact ⟨everyLine r hr,ok⟩
  · rw [← kr]
    exact prefixCost t hr (kr.symm ▸ Settlement76.checked_index g hg) D changes hc
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.finalRow
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.prefixCost
