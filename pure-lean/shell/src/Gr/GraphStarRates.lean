import Reprice725
import GraphStarPaid
import C725Cross
import C725LocalLift
import S2Sound
import S2Det63
import Cold4
import Cold725Triple
import GraphStarSupport
import PacketSheetWave76725

-- begin GraphStarPort
section
/- A Thomson.Radix.Collection.price is written in the stored integer units.  The three different
   allowances cannot be reused; their signed expenses are added once.
   The actual coefficient identities are still required for every row. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
open Thomson.DelaunayHandoff ThreePhysicalGraphs Input725
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.Radix.Collection Thomson.Radix.Collection.B6
open Thomson.Radix.Fan.C725Pay
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
set_option Elab.async false

def rate (w : Coef) : ℝ := (w.a:ℝ) / (den w:ℝ)
def gross (w : Coef) : ℝ :=
    ((w.g:ℝ) * (w.q:ℝ) * (Thomson.Price725.unit:ℝ) * (w.base:ℝ) +
      (w.a:ℝ) * ((w.before:ℝ) + (w.chord:ℝ) + (w.credit:ℝ))) / (den w:ℝ)
theorem no_double_debit (w : Coef) :
    (head w:ℝ) / (den w:ℝ) =
      gross w - rate w * ((w.shift:ℝ)+(w.support:ℝ)+(w.fee:ℝ)) := by
  unfold gross head rate
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem rate_nonnegative {w : Coef} {r : Thomson.Price725.Row}
    (hw : valid w r = true) : 0 ≤ rate w := by
  obtain ⟨ha,_,_,hd,_⟩ := of_decide_eq_true hw
  exact div_nonneg (by exact_mod_cast ha.le) (by exact_mod_cast hd.le)

structure Terms {i : ℕ} (t : Tables i) where
  locals : Account t.e
  aux : List (ExtraPart i)
  v : ℕ → Basis
  weights : ℕ → ℝ
  nn : ∀ j, 0 ≤ weights j
  scale : ℝ
  ok : 0 ≤ scale

def fullTerm (d : Packet) (p : Config) (n : ℕ → Dir)
    {i : ℕ} {t : Tables i} (u : Terms t) (q : ℝ) : ℝ :=
    accounted d p n u.locals +
    (u.aux.map (ExtraPart.cost p n)).sum +
    Global.sum t.block (fun j => Global.actual p j (u.v j)) u.weights +
    u.scale * Star.rawPrice p t.soc q

theorem post_cost {p : Config} (hp : physical p Face725)
    (e : Thomson.PairModel.Edge) {q : ℝ}
    (cost : Star.baseline + Thomson.Radix.Collection.price (DX p e) Thomson.Radix.Fan.C725Pay.kernel ≤ energy p - q)
    (d : Packet) (n : ℕ → Dir) {i : ℕ} {t : Tables i} (u : Terms t) :
    ∃ s : Scheme t p, rest d p n s = fullTerm d p n u q := by
  obtain ⟨c,_,_,hg⟩ := cold_available hp e cost t.hr
  refine ⟨⟨u.locals,u.aux,u.v,u.weights,u.nn,c,u.scale,u.ok⟩,?_⟩
  unfold rest fullTerm
  dsimp only
  rw [hg]

theorem settle {w : Coef} (hw : 0 ≤ rate w)
    {ch paid angle objective d s f : ℝ}
    (hd : d ≤ (w.shift:ℝ)) (hs : s ≤ (w.support:ℝ)) (hf : f ≤ (w.fee:ℝ))
    (sum : gross w + ch + paid + angle ≤ objective + rate w * (d+s+f)) :
    (head w:ℝ)/(den w:ℝ) + ch + paid + angle ≤ objective := by
  have h := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd hs) hf) hw
  rw [no_double_debit]
  linarith only [sum,h]

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.post_cost
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.settle
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.no_double_debit
end

-- begin GraphStarCost
section
namespace Thomson.R731.Sq.Cold725
open Thomson.Radix Thomson.Radix.Collection Thomson.PairModel Thomson.Sem
open Thomson.FixedRows.B6 Thomson.Radix.Collection.B6
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 4500000
set_option Elab.async false

theorem fine_le {d c : ℕ} {v : List Arm} (ck : fine d c v) (x : ℕ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) : total x v ≤ (c : ℝ)/1000000000000000 := by
  have H := (le_abs_self _).trans (abs_value x hx (merge d v))
  rw [merge_eval x d v ck.2.1] at H
  have hh : (mass (merge d v) : ℝ)*1000000000000000 ≤ (d:ℝ)*c := by exact_mod_cast ck.2.2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ck.1 : (0:ℝ) < d)
  rw [← mul_div_assoc]
  exact H.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<1000000000000000)).mpr hh)

theorem scale_eq {p : Configuration 11} (hc : NoCollisions p) :
    Thomson.Radix.Collection.price (nu p) scaleA = energy p - Star.baseline -
      ((fourFee:ℝ)/1000000000000000 + (threeFee:ℝ)/1000000000000000) := by
  rw [← nu_obj p]
  norm_num [Thomson.Radix.Collection.price,scaleA,Thomson.Radix.value,nu_one hc,Star.baseline,fourFee,threeFee]
  <;> ring

private theorem collect_bill {d f z x pr t y l sc c g b m e α β : ℝ}
    (hf : 0 ≤ f) (ht : 0 ≤ t) (hz : z = 0)
    (hd : d + (f + (z + (x + (-pr + 0)))) ≤ α)
    (hc : pr = y)
    (hy : y + (t + (-l + 0)) ≤ β)
    (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hs : sc + (-g + (-l + (-c + (-b + 0)))) = 0)
    (he : sc = e - m - (α+β)) :
    m + d ≤ e - (x + c) := by
  linarith only [hf,ht,hz,hd,hc,hy,hg,hb,hs,he]

def cost725 (p : Configuration 11) (e : Edge) : ℝ :=
  Thomson.Radix.Collection.price (DX p e) local3 + Thomson.Radix.Collection.price (nu p) chA

def unmarked (p : Configuration 11) : ℝ :=
  Thomson.Radix.Collection.price (Four.sample p) localT + Thomson.Radix.Collection.price (nu p) chA

theorem cost_eq (p : Configuration 11) (e : Edge) :
    cost725 p e = unmarked p := by
  unfold cost725 unmarked
  rw [transfer p e matched]

theorem split_quote (p : Configuration 11) (r : ExactSoc.Record) :
    2 * Star.rawPrice p r (unmarked p) =
      ExactSoc.weight r * (energy p - Star.baseline)
       + Star.quotes r r.ch (Star.original.map (Star.fromRow p))
       - ExactSoc.weight r * Thomson.Radix.Collection.price (Four.sample p) localT
       - ExactSoc.weight r * Thomson.Radix.Collection.price (nu p) chA := by
  unfold Star.rawPrice unmarked
  ring

theorem unperturbed {p : Configuration 11} {m : ℝ} {e : Edge} (hp : Support w p m e) :
    Star.baseline + Thomson.Radix.Collection.price (DX p e) Fan.C725Pay.kernel ≤ energy p - cost725 p e := by
  have hs := hp.unit
  have hc := hp.separated
  have dz : Thomson.Radix.Collection.price (DX p e) detArm = 0 := by
    rw [Thomson.Radix.Collection.price,Ideal.built_zero hs e finalPrice,zero_div]
  have hd := fine_le dCheck (DX p e) (supportDX hp)
  have ht := fine_le tCheck (Four.sample p) (sample_bound hs)
  simp only [dList,total,neg_price] at hd
  simp only [tList,total,neg_price] at ht
  have hl : 0 ≤ Thomson.Radix.Collection.price (nu p) legA := pay_curve hs hc hleg
  have hu : Thomson.Radix.Collection.price (nu p) uA = Thomson.Radix.Collection.price (Four.sample p) univRow := single_price hs hc small
  have hz : 0 ≤ Thomson.Radix.Collection.price (nu p) scalarRow := by
    rw [Thomson.Radix.Collection.price]
    exact div_nonneg (polynomial hp (by norm_num [w]) intervals) (Nat.cast_nonneg _)
  have st := tested (nu p) coeffOK
  simp only [scalarList,total,neg_price,hu] at st
  exact collect_bill (Cold4.positive p hs e) (colT_pos hp) dz hd
    (transfer p e crossing) ht hl hz st (scale_eq hc)

theorem charged {p : Configuration 11} (hp : ThreePhysicalGraphs.physical p Thomson.Graph18.Joined.CorridorQ.Face725) (he : energy p ≤ comparisonU) :
    ∀ (d : Thomson.Graph18.Joined.CorridorQ.Packet) (n : ℕ → Dir)
      {i : ℕ} {t : Tables i} (u : Terms t),
        ∃ s : Scheme t p, rest d p n s = fullTerm d p n u (unmarked p) := by
  obtain ⟨m,e,hs⟩ := support hp.1 hp.2.1 he (by
    intro i j h
    have h' := dcap hp h
    unfold D at h'
    linarith only [h'])
  have bp := unperturbed hs
  rw [cost_eq] at bp
  exact fun d n _ _ u => post_cost hp e bp d n u

end
end Thomson.R731.Sq.Cold725
#print axioms Thomson.R731.Sq.Cold725.unperturbed
#print axioms Thomson.R731.Sq.Cold725.charged
#print axioms Thomson.R731.Sq.Cold725.split_quote
end

-- begin GraphStarRows76
section
namespace Thomson.Graph18.Joined
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Sectors Thomson.Graph18 Thomson.Frame3D Real Thomson.G260 Angular CompactRoute
open Envelope725 PhysicalAngle725 Span725 CorridorQ Route725 Concrete725
open CorridorQ.Input725
namespace CorridorQ.Physical725.Reprice
open Thomson.Price725 Thomson.Price725.Scalar
open Thomson.R731.Sq.Cold725
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
set_option Elab.async false
namespace Settlement76

structure Defect (w : Coef) where
  changes : List Change
  width : ℕ
  den : ℕ
  clip : ℤ
  fee : ℤ
  widthPos : 0 < width
  denPos : 0 < den
  shiftLimit : clip ≤ w.shift
  feeLimit : fee ≤ w.fee
  boxLimit : (budget changes:ℤ) ≤ w.support * den * width

def Defect.cost {w : Coef} (z : Defect w) (x : ℕ → ℝ) : ℝ :=
  z.clip + impact x z.changes / (z.den : ℝ) + z.fee

theorem cancel {w : Coef} (hw : 0 ≤ rate w) (z : Defect w)
    {x : ℕ → ℝ} (hx : ∀ a ∈ z.changes, |x a.slotId| * (z.width:ℝ) ≤ a.bound)
    {c r a m : ℝ}
    (expand : gross w + c + r + a ≤ m + rate w * z.cost x) :
    (head w:ℝ) / (den w:ℝ) + c + r + a ≤ m := by
  have hs := budget_fraction z.widthPos hx z.denPos z.boxLimit
  exact settle hw (by exact_mod_cast z.shiftLimit : (z.clip:ℝ) ≤ w.shift) hs
    (by exact_mod_cast z.feeLimit : (z.fee:ℝ) ≤ w.fee) expand

def Remaining (g : SheetWave76725.CheckedGroup) (i : ℕ) : Prop :=
  ∀ (r : Array725.Line), r ∈ Array725.data → r.k = g.key → r.i = i →
  ∀ (w : Coef), table[i]? = some w → ∀ t : Tables i,
  ∀ p : Config, physical p Face725 → energy p ≤ comparisonU →
    Supports p (source g.key).domain → ∀ n, fit p n →
    ∃ (u : Terms t) (l h : Site → ℝ) (nu : Angular.Row → ℝ)
        (z : Defect w) (x : ℕ → ℝ),
      (∀ j, 0 ≤ l j) ∧ (∀ j, 0 ≤ h j) ∧ (∀ j ∈ rows725, 0 ≤ nu j) ∧
      (∀ a ∈ z.changes, |x a.slotId| * (z.width:ℝ) ≤ a.bound) ∧
      gross w + ChordPrice.paid p (source g.key).domain r.ps +
        fullTerm (source g.key) p n u (unmarked p) +
        SheetWave76725.value g.chart p l h nu ≤
        (Thomson.Price725.unit:ℝ)*objective (atEntry i) p + rate w * z.cost x

theorem price_row {g : SheetWave76725.CheckedGroup} {i : ℕ} (hi : i < 402)
    (h : Remaining g i) : expansionWave76 g i := by
  intro r hr rk ri w hw t p hp he hd n hn
  have post := charged hp he
  obtain ⟨u,l,a,nu,z,x,hl,ha,hnn,hx,hb⟩ :=
    h r hr rk ri w hw t p hp he hd n hn
  obtain ⟨s,hs⟩ := post (source g.key) n u
  refine ⟨s,l,a,nu,hl,ha,hnn,?_⟩
  rw [hs]
  exact cancel (rate_nonnegative (scalar_valid hi hw)) z hx hb

theorem checked_index (g : SheetWave76725.CheckedGroup) (hg : g ∈ SheetWave76725.checked) :
    g.key < 76 := by
  have test : SheetWave76725.checked.all (fun y => decide (y.key < 76)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test g hg)

theorem via_table
    (h : ∀ g ∈ SheetWave76725.checked, ∀ i ∈ (source g.key).rows, Remaining g i)
    (rem : ∀ k ∈ SheetWave76725.pending, ∀ i ∈ (source k).rows, Balance k i)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  refine registered_with_anglesWave76 ?_ rem p hn
  intro g hg i hi
  have hk := checked_index g hg
  exact price_row (validRows g.key hk i hi) (h g hg i hi)

theorem via_full_table
    (h : ∀ g ∈ SheetWave76725.checked, ∀ i ∈ (source g.key).rows, Remaining g i)
    (p : Config) (hn : Registered.Cell 725 p) : comparisonU < energy p := by
  refine via_table h ?_ p hn
  simp [SheetWave76725.pending]

end Settlement76
end
end CorridorQ.Physical725.Reprice
end Thomson.Graph18.Joined
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Settlement76.price_row
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Settlement76.via_table
#check Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Settlement76.via_table
#check Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Settlement76.via_full_table
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Settlement76.via_full_table
end
