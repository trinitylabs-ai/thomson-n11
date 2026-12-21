import Input725
/- Formal route check. The remaining input prices are explicit hypotheses. -/
namespace Thomson.Graph18.Joined.CorridorQ.Input725
open Thomson.DelaunayHandoff ThreePhysicalGraphs
set_option maxHeartbeats 36000000
set_option maxRecDepth 32000
set_option Elab.async true

def yes (i : ℕ) := validNode tape source i
def lastTest (u : Route) : Bool := ends tape count u (exits[u.1]?.getD ⟨0,0⟩)
theorem covers54 : pathTable.all lastTest = true := by decide +kernel
theorem finalPass : ∀ u ∈ pathTable, ∃ r, ends tape count u r = true :=
  fun u h => ⟨exits[u.1]?.getD ⟨0,0⟩, List.all_eq_true.mp covers54 u h⟩

def g0 : List ℕ := List.range' 0 20
theorem T0 : g0.all yes = true := by decide +kernel
def g20 : List ℕ := List.range' 20 20
theorem T20 : g20.all yes = true := by decide +kernel
def g40 : List ℕ := List.range' 40 20
theorem T40 : g40.all yes = true := by decide +kernel
def g60 : List ℕ := List.range' 60 20
theorem T60 : g60.all yes = true := by decide +kernel
def g80 : List ℕ := List.range' 80 20
theorem T80 : g80.all yes = true := by decide +kernel
def g100 : List ℕ := List.range' 100 20
theorem T100 : g100.all yes = true := by decide +kernel
def g120 : List ℕ := List.range' 120 20
theorem T120 : g120.all yes = true := by decide +kernel
def g140 : List ℕ := List.range' 140 20
theorem T140 : g140.all yes = true := by decide +kernel
def g160 : List ℕ := List.range' 160 20
theorem T160 : g160.all yes = true := by decide +kernel
def g180 : List ℕ := List.range' 180 20
theorem T180 : g180.all yes = true := by decide +kernel
def g200 : List ℕ := List.range' 200 20
theorem T200 : g200.all yes = true := by decide +kernel
def g220 : List ℕ := List.range' 220 20
theorem T220 : g220.all yes = true := by decide +kernel
def g240 : List ℕ := List.range' 240 20
theorem T240 : g240.all yes = true := by decide +kernel
def g260 : List ℕ := List.range' 260 20
theorem T260 : g260.all yes = true := by decide +kernel
def g280 : List ℕ := List.range' 280 20
theorem T280 : g280.all yes = true := by decide +kernel
def g300 : List ℕ := List.range' 300 20
theorem T300 : g300.all yes = true := by decide +kernel
def g320 : List ℕ := List.range' 320 20
theorem T320 : g320.all yes = true := by decide +kernel
def g340 : List ℕ := List.range' 340 11
theorem T340 : g340.all yes = true := by decide +kernel
theorem order : List.range count = g0 ++ g20 ++ g40 ++ g60 ++ g80 ++ g100 ++ g120 ++ g140 ++ g160 ++ g180 ++ g200 ++ g220 ++ g240 ++ g260 ++ g280 ++ g300 ++ g320 ++ g340 := by decide +kernel
theorem checked : (List.range count).all yes = true := by
  rw [order]
  simp only [List.all_append,T0,T20,T40,T60,T80,T100,T120,T140,T160,T180,T200,T220,T240,T260,T280,T300,T320,T340,Bool.and_self]
theorem entries : ∀ i < count, validNode tape source i = true :=
  fun i h => List.all_eq_true.mp checked i (List.mem_range.mpr h)

theorem energy725_if (prices : Priced source) {x : Configuration 11} (h : Registered.Cell 725 x) :
    comparisonU < energy x := finish entries prices finalPass h
end Thomson.Graph18.Joined.CorridorQ.Input725
#print axioms Thomson.Graph18.Joined.CorridorQ.Input725.energy725_if
