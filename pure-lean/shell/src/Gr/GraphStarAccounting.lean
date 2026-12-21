import GraphStarPhysical
import HarmonicTargetSound

/- Retain the actual value of each natural sector in the signed price row.
   The older bound only needs nonnegativity after aggregation. -/
namespace Thomson.Radix.Fan
open Finset Thomson.Solid.Jet Ideal Collection Collection.B6 Thomson.PairModel Thomson.PairEdge
open Thomson.FixedRows.B6
open Thomson.Graph18.Joined.CorridorQ.Physical725.Star
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
set_option Elab.async false

def sheetCost (p : Config) (x : Input) := unitScale * physical p x.runVal

theorem sheetTotal (p : Config) {v : Book}
    (h : ∀ t ∈ v, t.1.valid ∧ safe t.1 t.2 = true) :
    ((v.map Prod.fst).map (sheetCost p)).sum =
      unitScale * physical p (fun z => allcost z (attached v)) := by
  induction v with
  | nil => simp [attached,allcost,physical]
  | cons a v ih =>
    have ha := h a List.mem_cons_self
    have hr := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.sum_cons,hr]
    change _ = unitScale * physical p (fun z =>
      allcost z (staged a.1 a.2 ++ attached v))
    simp_rw [allcost_append,staged_apply ha.2]
    rw [phy_plus,mul_add]
    rfl

theorem sheetPrice {p : Config} (hs : OnUnitSphere p) (e : Edge) {v : Book}
    (h : ∀ t ∈ v, t.1.valid ∧ safe t.1 t.2 = true) (hr : ranged (attached v) = true)
    {rs : List Raw} (he : Traced (attached v) 0 rs)
    {n : ℕ} {r : Vec} (hl : rs.length = 102) (hn : n ≤ 20) (hq : quiet rs n = true)
    (ha : Account rs 0 n r) {a : Arm} {w : List ℕ} {f : ℕ}
    (hd : due a w f r = true) (hf : f * a.1 = (110 * 10^45)^2) :
    ((v.map Prod.fst).map (sheetCost p)).sum = price (DX p e) a := by
  have hv := ha.sound p hs e
  have hz : physical p (fun z => upto z rs 0) = 0 := by simp [upto,physical]
  have hx : (fun z => upto z rs n) = (fun z => priceTrace z 0 rs) := by
    funext z
    rw [upto_quiet hn hq]
    exact priceBijection _ hl _
  have ht : (fun z => allcost z (attached v)) = (fun z => priceTrace z 0 rs) := by
    funext z
    have hp := trace_price he z
    rw [marked_sum z _ hr] at hp
    simpa only [range_zero,sum_empty,zero_add] using hp.symm
  rw [hz,zero_add,hx] at hv
  rw [sheetTotal p h,ht,← hv]
  simp only [due,Bool.and_eq_true,decide_eq_true_eq] at hd
  have hz' := zero_eval (DX p e) _ hd.2
  rw [join_eval,sorted_eval,value_scale,lowerPrice p e hd.1.2] at hz'
  push_cast at hz'
  have hr' : value (DX p e) r = (f:ℝ) * value (DX p e) a.2 := by
    linarith only [hz']
  have heq : (f:ℝ) * (a.1:ℝ) = ((110:ℝ) * 10^45)^2 := by exact_mod_cast hf
  have h1 : (0:ℝ) < (a.1:ℝ) := by exact_mod_cast hd.1.1.1
  have h2 : (0:ℝ) < (f:ℝ) := by exact_mod_cast hd.1.1.2
  unfold price unitScale
  rw [hr',← heq]
  field_simp

theorem keepNatural {p : Config} (hs : OnUnitSphere p) {v : Book}
    (h : ∀ t ∈ v, t.1.valid ∧ safe t.1 t.2 = true)
    (es : List ChannelRow) (others : List Input)
    (splitRows : v.map Prod.fst = es.map ChannelRow.t ++ others) :
    charge p es ≤ ((v.map Prod.fst).map (sheetCost p)).sum := by
  rw [splitRows,List.map_append,List.sum_append,List.map_map]
  refine le_add_of_nonneg_right ?_
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  have hin : a ∈ v.map Prod.fst := by
    rw [splitRows]
    exact List.mem_append.mpr (.inr ha)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hin
  exact mul_nonneg (show 0 ≤ unitScale by unfold unitScale; positivity)
    (from_input hs (h b hb).1)

end
end Thomson.Radix.Fan
#print axioms Thomson.Radix.Fan.sheetPrice
#print axioms Thomson.Radix.Fan.keepNatural
