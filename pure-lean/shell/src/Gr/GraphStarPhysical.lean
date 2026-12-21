import SharedStar725
import BatchWave

/- The common Schur matrices are constructed directly on the physical
   11-point configuration using the ordered-edge harmonic features.
   Each panel has one singleton (constant for l=0), then the original
   unmodified COLD68 columns.  The positive branch is not inverted. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Star
open Thomson.Radix Thomson.Radix.Panel Thomson.Radix.Fan
open Thomson.Solid Thomson.Solid.Jet Finset
open Thomson.DelaunayHandoff ThreePhysicalGraphs
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000
set_option Elab.async false

def unitScale : ℝ := 1 / ((110:ℝ) * 10^45)^2

structure ChannelRow where
  t : Thomson.Radix.Fan.Input
  anchor : ℤ

def colF (t : Thomson.Radix.Fan.Input) (v : ℕ) : Feature :=
  mixed t.A.n t.feat (fun k => (t.A.col v k:ℝ))

def nodeF (e : ChannelRow) : ℕ → Feature
  | 0 => fun u k => ((e.anchor:ℝ) * (if e.t.l = 0 then 1 else 11)) * atom e.t.l 0 u k
  | j+1 => colF e.t ((e.t.A.cols[j]?).getD 0)

def gramPrice (p : Config) (t : Thomson.Radix.Fan.Input) (f g : Feature) : ℝ :=
  unitScale * Jet.physical p (couple t.odd t.l f g)

def fromRow (p : Config) (e : ChannelRow) : Panel :=
  (e.t.A.cols.length, sym (gramPrice p e.t) (nodeF e))

theorem gram2 {p : Config} (hp : OnUnitSphere p)
    (t : Thomson.Radix.Fan.Input) (ht : t.l ≤ 16) (g : ℕ → Feature) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range 2, ∑ j ∈ range 2, v i * gramPrice p t (g i) (g j) * v j := by
  have h := price_psd hp t.odd ht g 2 v
  apply le_trans (mul_nonneg (show 0 ≤ unitScale by unfold unitScale; positivity) h)
  apply le_of_eq
  simp only [Finset.mul_sum,priceMatrix,gramPrice]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem panel_valid {p : Config} (hp : OnUnitSphere p) {e : ChannelRow}
    (he : e.t.valid) : positive (fromRow p e) := by
  exact two (gramPrice p e.t) (gram2 hp e.t he.1)
    ⟨0,e.t.A.cols.length,0,0,0⟩ (nodeF e)

theorem tabulate (xs : List ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range xs.length, f ((xs[i]?).getD 0)) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      List.map_cons,List.sum_cons]
    rw [ih]
    ring

theorem contracted (t : Thomson.Radix.Fan.Input) (z : Six) (vs : List ℕ) :
    (vs.map (fun v => couple t.odd t.l (colF t v) (colF t v) z)).sum =
    ∑ i ∈ range t.A.n, ∑ j ∈ range t.A.n,
      (((vs.map (fun v => t.A.col v i * t.A.col v j)).sum:ℤ):ℝ) *
        couple t.odd t.l (t.feat i) (t.feat j) z := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h : couple t.odd t.l (colF t v) (colF t v) z =
        ∑ i ∈ range t.A.n, ∑ j ∈ range t.A.n,
          ((t.A.col v i:ℝ)*(t.A.col v j:ℝ)) * couple t.odd t.l (t.feat i) (t.feat j) z :=
      polarize t.odd t.l t.A.n t.feat (fun i => (t.A.col v i:ℝ)) z
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,add_mul,
      sum_add_distrib,h,ih]

theorem run_identity {t : Thomson.Radix.Fan.Input} (ht : t.valid) (z : Six) :
    (t.A.cols.map (fun v => couple t.odd t.l (colF t v) (colF t v) z)).sum = t.runVal z := by
  rw [contracted]
  trans act (t.grid z) (z.op t.odd t.l)
  · unfold Input.grid
    rw [weight_apply]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have eq := Panel.Basis.from_strips ht.2.2.2.2.1 (Input.complete ht) i j
      (by simpa using mem_range.mp hi) (mem_range.mp hj)
    rw [Nat.zero_add] at eq
    rw [← eq]
    rfl
  rw [evalChart,Input.runVal]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have hl := ht.1
  apply congrArg (fun s : ℝ => signK k * coeffMag t.l k * s)
  symm
  exact partial_congr z _ fun i hi j hj => run_rep z _ _ (first ht z) k i j (by omega) (by omega)

theorem pack_sum (p : Config) (t : Thomson.Radix.Fan.Input) (vs : List ℕ) :
    (vs.map fun v => gramPrice p t (colF t v) (colF t v)).sum =
    unitScale * Jet.physical p (fun z =>
      (vs.map fun v => couple t.odd t.l (colF t v) (colF t v) z).sum) := by
  induction vs with
  | nil => simp [Jet.physical]
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,phy_plus,mul_add]
    rw [ih]
    rfl

theorem panel_bill {e : ChannelRow} (p : Config) (he : e.t.valid) :
    bill (fromRow p e) = unitScale * Jet.physical p e.t.runVal := by
  unfold bill fromRow
  trans ∑ i ∈ range e.t.A.cols.length, gramPrice p e.t
    (colF e.t ((e.t.A.cols[i]?).getD 0)) (colF e.t ((e.t.A.cols[i]?).getD 0))
  · refine sum_congr rfl fun i _ => ?_
    simp only [sym,nodeF]
    ring
  rw [tabulate e.t.A.cols (fun v => gramPrice p e.t (colF e.t v) (colF e.t v)),
      pack_sum,funext (run_identity he)]

def charge (p : Config) (es : List ChannelRow) :=
  (es.map fun e => unitScale * Jet.physical p e.t.runVal).sum

def usable (es : List ChannelRow) : Prop :=
  es.map (fun e => e.t.A.cols.length) = ExactSoc.shape ∧ ∀ e ∈ es, e.t.valid

theorem concrete {p : Config} (hp : OnUnitSphere p)
    {es : List ChannelRow} (he : usable es) {b q : ℝ}
    (cost : b + charge p es ≤ energy p - q) :
    Shared p b q (es.map (fromRow p)) := by
  refine ⟨?_,?_,?_⟩
  · rw [List.map_map]
    exact he.1
  · intro y hy
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hy
    exact panel_valid hp (he.2 e h)
  · rw [List.map_map]
    have hh : es.map (bill ∘ fromRow p) =
        es.map (fun e => unitScale * Jet.physical p e.t.runVal) :=
      List.map_congr_left fun e h => panel_bill p (he.2 e h)
    rw [hh]
    exact cost

end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Star
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.panel_valid
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.panel_bill
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Star.concrete
