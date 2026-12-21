import Final725
import Bill725
import G725Local

/- An exact bridge from a physical lower estimate for the *repriced*
   signed objective to the previously checked, stricter payment table.
   No raw numerical objective is used on an infeasible low-energy domain. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Price725
open G725Local
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
set_option Elab.async true

noncomputable def signed (r : Thomson.Price725.Row) (p : Configuration 11) : ℝ :=
  if r.role = 1 then -dot (p (site r.i)) (p (site r.j)) else objective r p

theorem pay {p : Configuration 11} (h : physical p Face725) (he : energy p ≤ comparisonU)
    (r : Thomson.Price725.Row) (b : Bill.RowCost) (ok : Bill.accepted b r = true)
    (good : (Bill.net b : ℝ) ≤ b.den * ((Thomson.Price725.unit : ℝ) * signed r p)) :
    (payment r : ℝ) ≤ (Thomson.Price725.unit : ℝ) * objective r p := by
  obtain ⟨d,u⟩ := (of_decide_eq_true ok :
    0 < b.den ∧ Bill.amount r * b.den < Bill.net b)
  have pos : (0 : ℝ) < b.den := by exact_mod_cast d
  have t : (Bill.amount r : ℝ) * b.den < Bill.net b := by exact_mod_cast u
  have a := lt_of_lt_of_le t good
  rw [mul_comm (b.den : ℝ)] at a
  have q := lt_of_mul_lt_mul_right a pos.le
  by_cases h0 : r.role = 0
  · simp only [Bill.amount,signed,h0,if_true,if_false,objective,ite_true] at q
    norm_num [Thomson.Price725.unit,Thomson.Price725.upper,comparisonU] at he q
    exfalso
    linarith only [he,q]
  by_cases h1 : r.role = 1
  · have d1 := (Thomson.dot_bounds (h.1 (site r.i)) (h.1 (site r.j))).1
    simp [Bill.amount,signed,h0,h1,Thomson.Price725.unit] at q
    exfalso
    linarith only [d1,q]
  simpa only [Bill.amount,signed,if_neg h0,if_neg h1] using q.le

def ForEntry (i : ℕ) (b : Bill.RowCost) (e : G725Local.Entry) (x : Configuration 11) : Prop :=
  (∀ z ∈ e.codes, good e.fmt z) →
    (Bill.net b : ℝ) ≤ b.den * ((Thomson.Price725.unit : ℝ) * signed (atEntry i) x)

def OnDomain (d : Packet) : Prop :=
  ∀ x : Configuration 11, physical x Face725 → energy x ≤ comparisonU →
    Supports x d.domain → ∀ i ∈ d.rows,
    ∀ b, Bill.costs[i]? = some b → ∀ e ∈ G725Local.entries, e.idx = i → ForEntry i b e x

theorem lift {d : Packet} (h : OnDomain d) (idx : ∀ i ∈ d.rows, i < 402) : RealPrices d := by
  intro x hx he hd i hi
  have lt := idx i hi
  have hl : i < Thomson.Price725.records.length := by rw [Thomson.Price725.counts.1]; exact lt
  obtain ⟨c,hc,ok⟩ := Bill.pair Bill.allBills hl
  have hx' : i ∈ G725Local.entries.map G725Local.Entry.idx := by
    rw [G725Local.all402.1]
    exact List.mem_range.mpr lt
  obtain ⟨e,eh,ei⟩ := List.mem_map.mp hx'
  have o : Bill.accepted c (atEntry i) = true := by
    simp only [atEntry,List.getElem?_eq_getElem hl,Option.getD_some]
    exact ok
  exact pay hx he _ _ o (h x hx he hd i hi c hc e eh ei (G725Local.all402.2.2 _ eh).2)

end Thomson.Graph18.Joined.CorridorQ.Physical725
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.pay
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.lift
