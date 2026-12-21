import GraphStarTight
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


open Thomson.R731.Sq.Cold725
namespace Balance
def account (d : Packet) (w : Coef) (r : Array725.Line) (a : Assembly) :=
  constArm w :: (quotes d.domain r.ps ++ a.costs ++ a.angles ++ a.target)

def settled (d : Packet) (s : Scale) (xs : List Arm) : Prop :=
  ∀ {p : Config} {n : ℕ → Dir}, physical p Face725 → fit p n → Supports p d.domain →
    Collection.total (applySlot s p n) xs ≤ 0

theorem byDebit {d : Packet} {s : Scale} {xs : List Arm} (den : ℕ)
    (hc : Tight.pass d s den xs = true) : settled d s xs :=
  fun hp hn hd => Tight.ok hp hn hd s hc

def accepts (d : Packet) (w : Coef) (r : Array725.Line) (a : Assembly) : Prop :=
  ready a.scale d.domain = true ∧ settled d a.scale (account d w r a)

theorem settle_arms {g : SheetWave76725.CheckedGroup} {i : ℕ}
    {w : Coef} {r : Array725.Line} (ri : r.i = i) (rk : r.k = g.key)
    (hw : valid w (atEntry i) = true) {t : Tables i} {p : Config} {n : ℕ → Dir}
    (hp : physical p Face725) (hd : Supports p (source g.key).domain) (hn : fit p n)
    (a : Assembly) (ha : accepts (source g.key) w r a)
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
  rw [accepts] at ha
  obtain ⟨ok,ck⟩ := ha
  have hsum := ck hp hn hd
  unfold account at hsum
  have eq := (order rk ri (ready_sound hp n ok)).1
  rw [Collection.total,constant_price hw,append_prices,append_prices,append_prices,← eq] at hsum
  linarith only [hsum,cp,ap,tp]

def Covered (g : SheetWave76725.CheckedGroup) (i : ℕ) : Prop :=
  ∀ (r : Array725.Line), r ∈ Array725.data → r.k = g.key → r.i = i →
  ∀ (w : Coef), table[i]? = some w → ∀ t : Tables i,
  ∃ a : Assembly, accepts (source g.key) w r a ∧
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

def Checked (g : SheetWave76725.CheckedGroup) (i : ℕ) (a : Plan) :=
  ∀ (r : Array725.Line), Array725.data[i]? = some r →
  ∀ (w : Coef), table[i]? = some w → accepts (source g.key) w r (a.write g i)

theorem plan_sound (g : SheetWave76725.CheckedGroup) (hg : g ∈ SheetWave76725.checked)
    (i : ℕ) (hi : i ∈ (source g.key).rows) (a : Plan) (hc : Checked g i a)
    (paid : ∀ t : Tables i, Costed (source g.key) t a) : Covered g i := by
  intro r hr _ ri w hw t
  have pass := hc r (chordAt hr ri) w hw
  refine ⟨a.write g i,pass,?_⟩
  intro p hp he hs n hn
  have hk := Settlement76.checked_index g hg
  rw [accepts] at pass
  have hx := rooted_slots (ready_sound hp n pass.1) (allKeys hk)
  obtain ⟨u,hu⟩ := paid t p hp he hs n hn
  refine ⟨u, (fun j => share a.numbers.den (a.numbers.lower j)),
    (fun j => share a.numbers.den (a.numbers.upper j)),
    (fun j => share a.numbers.den (a.numbers.edge j)),
    (fun _ => share_nonneg _ _), (fun _ => share_nonneg _ _),
    (fun _ _ => share_nonneg _ _),hu,angles_read a.numbers g.chart a.frame p n,?_⟩
  change -((Thomson.Price725.unit:ℝ)*objective (atEntry i) p) ≤ Collection.total (applySlot (routed a.frame) p n)
    (signedAim (atEntry i) :: a.change.map Conversion.arm)
  change rooted p (applySlot (routed a.frame) p n) at hx
  rw [Collection.total,free_transfers hp hx,add_zero,
    aim_read hp hx rfl _ (positiveOrient (validRows _ hk i hi))]

theorem finalize (plans : ∀ g ∈ SheetWave76725.checked, ∀ i ∈ (source g.key).rows,
    ∃ a : Plan, Checked g i a ∧ ∀ t : Tables i, Costed (source g.key) t a)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  refine from_arms ?_ p hn
  intro g hg i hi
  obtain ⟨a,ha,ht⟩ := plans g hg i hi
  exact plan_sound g hg i hi a ha ht

def netOK (g : SheetWave76725.CheckedGroup) (i : ℕ) (r : Array725.Line) (w : Coef)
    (a : Plan) : Prop :=
  let z := a.write g i
  settled (source r.k) z.scale (account (source r.k) w r z)
theorem finalRow (g : SheetWave76725.CheckedGroup) (hg : g ∈ SheetWave76725.checked)
    (i : ℕ) (t : Tables i) {r : Array725.Line} (hr : r ∈ Array725.data)
    (kr : r.k = g.key) (ir : r.i = i) {w : Coef} (hw : table[i]? = some w)
    (D : ℕ) (changes : List Conversion) {extra : List Arm}
    {a b : ℕ} (hc : Quoted t r a b extra)
    (ok : netOK g i r w (prefixPlan t r D changes extra)) :
    ∃ v : Plan, Checked g i v ∧ ∀ t' : Tables i, Costed (source g.key) t' v := by
  refine ⟨prefixPlan t r D changes extra, ?_, ?_⟩
  · intro r' hr' w' hw'
    have er := Option.some.inj (hr'.symm.trans (chordAt hr ir))
    have ew := Option.some.inj (hw'.symm.trans hw)
    subst r' w'
    rw [← kr,accepts]
    exact ⟨everyLine r hr,ok⟩
  · rw [← kr]
    exact prefixCost t hr (kr.symm ▸ Settlement76.checked_index g hg) D changes hc
end Balance
end
end CorridorQ.Physical725.Reprice.Ledger
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Balance.finalize
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.Balance.finalRow
