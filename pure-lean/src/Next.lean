import JoinStar
import Fixed260
import All260
import Sound260
import PriceFive
namespace Thomson.Graph18
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Fixed
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

theorem supports260 : G260.FixedSupports := by
  constructor
  · intro x y z hx hy hz hs
    have hh := checked traceA (x:=x) (y:=y) (z:=z) (p:=priceA) (X:=⟨left18,right18⟩)
      (Y:=⟨left18,right18⟩) (Z:=⟨left18,G260.rimHi⟩) hx hy hz hs passA
    norm_num [Price.claim,priceA] at hh ⊢
    linarith only [hh]
  · intro x y z hx hy hz hs
    have hh := checked traceB (x:=x) (y:=y) (z:=z) (p:=priceB) (X:=⟨left18,right18⟩)
      (Y:=⟨left18,right18⟩) (Z:=⟨left18,G260.rimHi⟩) hx hy hz hs passB
    norm_num [Price.claim,priceB] at hh ⊢
    linarith only [hh]
  · intro x y z hx hy hz hs
    have hh := checked traceC (x:=x) (y:=y) (z:=z) (p:=priceC) (X:=⟨left18,right18⟩)
      (Y:=⟨left18,right18⟩) (Z:=⟨left18,right18⟩) hx hy hz hs passC
    norm_num [Price.claim,priceC] at hh ⊢
    linarith only [hh]
  · intro x y z hx hy hz hs
    have hh := checked traceD (x:=x) (y:=y) (z:=z) (p:=priceD) (X:=⟨left18,right18⟩)
      (Y:=⟨left18,right18⟩) (Z:=⟨left18,right18⟩) hx hy hz hs passD
    norm_num [Price.claim,priceD] at hh ⊢
    linarith only [hh]
  · intro x y z hx hy hz hs
    have hh := checked traceR (x:=x) (y:=y) (z:=z) (p:=priceR) (X:=⟨left18,G260.rimHi⟩)
      (Y:=⟨left18,G260.rimHi⟩) (Z:=⟨left18,G260.rimHi⟩) hx hy hz hs passR
    norm_num [Price.claim,priceR] at hh ⊢
    linarith only [hh]
  · intro x y z hx hy hz hs
    have hh := checked traceF (x:=x) (y:=y) (z:=z) (p:=priceF) (X:=⟨left18,G260.rimHi⟩)
      (Y:=⟨left18,right18⟩) (Z:=⟨left18,right18⟩) hx hy hz hs passF
    norm_num [Price.claim,priceF] at hh ⊢
    linarith only [hh]
  · intro x y z hx hy hz hs
    have hh := checked traceG (x:=x) (y:=y) (z:=z) (p:=priceG) (X:=⟨left18,G260.rimHi⟩)
      (Y:=⟨left18,right18⟩) (Z:=⟨left18,right18⟩) hx hy hz hs passG
    norm_num [Price.claim,priceG] at hh ⊢
    linarith only [hh]

theorem no260 (p : Configuration 11) (h : Registered.Cell 260 p) : False :=
  G260.exclude_fixed supports260 p h

def geom12 : Finset ℕ := insert 260 geom11
def remaining32 : Finset ℕ := degreeSixIds.toFinset \ geom12
def four : Finset ℕ := {171,191,631,702}
def small11 : Finset ℕ := {172,257,426,438,486,682,727,853,854,963,1169}
def large4 : Finset ℕ := {724,725,726,1155}
def remaining19 : Finset ℕ := remaining32 \ Price13.chosen.toFinset

theorem counts : geom12.card = 12 ∧ remaining32.card = 32 ∧
    Price13.chosen.toFinset.card = 13 ∧ remaining19.card = 19 ∧
    remaining19 = four ∪ small11 ∪ large4 ∧ four.card = 4 ∧ small11.card = 11 ∧ large4.card = 4 :=
  by decide +kernel

theorem twelve_closed (g : ℕ) (hg : g ∈ geom12) (p : Configuration 11)
    (h : Registered.Cell g p) : False := by
  rcases Finset.mem_insert.mp hg with eq|he
  · subst g; exact no260 p h
  · exact eleven_closed g he p h

theorem assemble32 (rest : GraphObligations remaining32) :
    GraphObligations degreeSixIds.toFinset := by
  intro g hg p hp he hc
  by_cases h : g ∈ geom12
  · exact twelve_closed g h p hc
  · exact rest g (Finset.mem_sdiff.mpr ⟨hg,h⟩) p hp he hc

theorem assemble19 (tables : ∀ g ∈ Price13.chosen, Price13.Required g)
    (rest : GraphObligations remaining19) : GraphObligations degreeSixIds.toFinset := by
  apply assemble32
  intro g hg p hp he hc
  by_cases h : g ∈ Price13.chosen.toFinset
  · exact Price13.graph_five tables g h p hp he hc
  · exact rest g (Finset.mem_sdiff.mpr ⟨hg,h⟩) p hp he hc

theorem assemble (tables : ∀ g ∈ Price13.chosen, Price13.Required g)
    (individual : GraphObligations four) (small : GraphObligations small11)
    (large : GraphObligations large4) : GraphObligations degreeSixIds.toFinset := by
  apply assemble19 tables
  intro g hg
  rw [counts.2.2.2.2.1] at hg
  rcases Finset.mem_union.mp hg with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact individual g h
    · exact small g h
  · exact large g h
end Thomson.Graph18
#print axioms Thomson.Graph18.supports260
#print axioms Thomson.Graph18.no260
#print axioms Thomson.Graph18.counts
#print axioms Thomson.Graph18.twelve_closed
#print axioms Thomson.Graph18.assemble32
#print axioms Thomson.Graph18.assemble19
#print axioms Thomson.Graph18.assemble
