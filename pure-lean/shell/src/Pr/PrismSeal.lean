import BatchPrismEnd
import PrismLabel
import PrismTicket
import EarlyJetPrice74Final

/-! The only interface from the projection tables to the shell.
All three projections must use the very same lists of columns. -/
namespace Thomson.Prism.Route
open Thomson.EarlyJet.Price74 Thomson.DelaunayHandoff
open Thomson.DelaunayHandoff.ShellPhysical
open PackedShell.Stencil Frame33
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

theorem assemble4 {i : I} {k : Bool} {l m n p : List Poly} {a b c d : ℤ}
    (hl : Share i k l a) (hm : Share i k m b)
    (hn : Share i k n c) (hp : Share i k p d) :
    Share i k ((l++m)++(n++p)) (close4 a b c d) :=
  (hl.join hm (t:=summed a b) rfl).join (hn.join hp (t:=summed c d) rfl) rfl

theorem applyInvoice {i : I} {p : ℕ} {l m : List Poly} {a b : ℤ}
    (h : Fold.U.Same (Fold.U.cost all i (List.finRange 55)) (p:ℤ))
    (hl : Share i false l a) (hm : Share i true m b)
    (hc : checkTicket i p a b = true) : Tested ⟨l,m⟩ i :=
  approved (paidSun (l:=List.finRange 55) rfl h) hl hm (t:=ticket i p a b) hc

theorem close32 {l m : List Poly} {a b : ℤ}
    (hl : Share 0 false l a) (hm : Share 0 true m b)
    (hc : l.length ≤ 1600) (hd : m.length ≤ 220)
    (h0 : Tested ⟨l,m⟩ 0) (h1 : Tested ⟨l,m⟩ 1) (h2 : Tested ⟨l,m⟩ 2) :
    Goal32 := by
  have hs : Stable ⟨l,m⟩ := ⟨hl.ok,hm.ok,hc,hd⟩
  refine harvest hs ?_
  intro i
  rcases cases3 i with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

theorem bands32 (h : Goal32) (cap : CapChain.PhysicalPrices comparisonU)
    (hm : ∀ n, IntervalOne n) :
    ∀ k : ℕ, k ≤ 4 → RootCover.Band (RootCover.grid 50 11 k) (RootCover.grid 50 11 (k+1)) :=
  grid32 cap hm h

end
end Thomson.Prism.Route
#print axioms Thomson.Prism.Route.applyInvoice
#print axioms Thomson.Prism.Route.close32
#print axioms Thomson.Prism.Route.bands32
