import GraphStarRates
import GraphStarBalances

-- begin GraphStarClose
section
/- Only one signed ledger is rounded. In particular neither the absolute
   constant in the scalar ledger nor a second copy of the Laurent credit
   is added to the budget. -/
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice.Ledger
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.R731.Sq.Cold725
open Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 4500000
set_option Elab.async false

def constArm (w : Coef) : Arm :=
  ((den w).toNat, [(0,Thomson.Price725.Scalar.head w)])

theorem constant_price {w : Coef} {r : Thomson.Price725.Row} (ok : valid w r = true)
    (t : Scale) (p : Config) (n : ℕ → Dir) :
    Thomson.Radix.Collection.price (applySlot t p n) (constArm w) =
      (Thomson.Price725.Scalar.head w:ℝ)/(den w:ℝ) := by
  have e : ((den w).toNat:ℝ) = (den w:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (of_decide_eq_true ok).2.2.2.1.le
  simp only [Thomson.Radix.Collection.price,constArm,Thomson.Radix.value,applySlot,mul_one,add_zero,e]

theorem append_prices (x : ℕ → ℝ) (a b : List Arm) :
    Collection.total x (a ++ b) = Collection.total x a + Collection.total x b := by
  induction a with
  | nil => rw [List.nil_append,Collection.total,zero_add]
  | cons u us ih => rw [List.cons_append,Collection.total,ih,Collection.total,add_assoc]

structure Assembly where
  scale : Scale
  denominator : ℕ
  costs : List Arm
  angles : List Arm
  target : List Arm

def accepts (d : Packet) (w : Coef) (r : Array725.Line) (a : Assembly) :=
  ready a.scale d.domain &&
  testAll d a.scale a.denominator
    (constArm w :: (quotes d.domain r.ps ++ a.costs ++ a.angles ++ a.target))

theorem settle_arms {g : SheetWave76725.CheckedGroup} {i : ℕ}
    {w : Coef} {r : Array725.Line} (ri : r.i = i) (rk : r.k = g.key)
    (hw : valid w (atEntry i) = true) {t : Tables i} {p : Config} {n : ℕ → Dir}
    (hp : physical p Face725) (hd : Supports p (source g.key).domain) (hn : fit p n)
    (a : Assembly) (ha : accepts (source g.key) w r a = true)
    (u : Terms t) (l h : Site → ℝ) (nu : Angular.Row → ℝ)
    (cp : fullTerm (source g.key) p n u (unmarked p) ≤
      Collection.total (applySlot a.scale p n) a.costs)
    (ap : SheetWave76725.value g.chart p l h nu ≤
      Collection.total (applySlot a.scale p n) a.angles)
    (tp : -((Thomson.Price725.unit:ℝ)*objective (atEntry i) p) ≤
      Collection.total (applySlot a.scale p n) a.target) :
    (Thomson.Price725.Scalar.head w:ℝ)/(den w:ℝ) +
      ChordPrice.paid p (source g.key).domain r.ps +
      fullTerm (source g.key) p n u (unmarked p) + SheetWave76725.value g.chart p l h nu ≤
      (Thomson.Price725.unit:ℝ)*objective (atEntry i) p := by
  rw [accepts,Bool.and_eq_true] at ha
  obtain ⟨ok,ck⟩ := ha
  have hsum := all_ok hp hn hd a.scale ck
  have eq := (order rk ri (ready_sound hp n ok)).1
  rw [Collection.total,constant_price hw,append_prices,append_prices,append_prices,← eq] at hsum
  linarith only [hsum,cp,ap,tp]

def Covered (g : SheetWave76725.CheckedGroup) (i : ℕ) : Prop :=
  ∀ (r : Array725.Line), r ∈ Array725.data → r.k = g.key → r.i = i →
  ∀ (w : Coef), table[i]? = some w → ∀ t : Tables i,
  ∃ a : Assembly, accepts (source g.key) w r a = true ∧
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU →
    Supports p (source g.key).domain → ∀ n, fit p n →
    ∃ (u : Terms t) (l h : Site → ℝ) (nu : Angular.Row → ℝ),
    (∀ j, 0 ≤ l j) ∧ (∀ j, 0 ≤ h j) ∧ (∀ j ∈ rows725, 0 ≤ nu j) ∧
    fullTerm (source g.key) p n u (unmarked p) ≤ Collection.total (applySlot a.scale p n) a.costs ∧
    SheetWave76725.value g.chart p l h nu ≤ Collection.total (applySlot a.scale p n) a.angles ∧
    -((Thomson.Price725.unit:ℝ)*objective (atEntry i) p) ≤ Collection.total (applySlot a.scale p n) a.target

theorem row {g : SheetWave76725.CheckedGroup} {i : ℕ} (hi : i < 402)
    (h : Covered g i) : expansionWave76 g i := by
  intro r hr rk ri w hw t p hp he hd n hn
  obtain ⟨a,ha,f⟩ := h r hr rk ri w hw t
  obtain ⟨u,l,b,nu,hl,hb,hnu,cp,ap,tp⟩ := f p hp he hd n hn
  obtain ⟨s,hs⟩ := charged hp he (source g.key) n u
  refine ⟨s,l,b,nu,hl,hb,hnu,?_⟩
  rw [hs]
  exact settle_arms ri rk (scalar_valid hi hw) hp hd hn a ha u l b nu cp ap tp

theorem from_arms
    (h : ∀ g ∈ SheetWave76725.checked, ∀ i ∈ (source g.key).rows, Covered g i)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  refine registered_with_anglesWave76 ?_ ?_ p hn
  · intro g hg i hi
    exact row (validRows g.key (Settlement76.checked_index g hg) i hi) (h g hg i hi)
  · simp [SheetWave76725.pending]

end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.from_arms
#check Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.from_arms
end
