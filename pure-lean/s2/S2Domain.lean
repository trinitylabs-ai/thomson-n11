import BatchCore

namespace Thomson.R731.Sq
open Thomson.PairModel Thomson.DelaunayHandoff
/-- The unmarked domain needs only one witness of the maximal dot.
The certificate will not depend on its identity. -/
def w : Window := ⟨-1, 283449/500000, 9/10, 2⟩
theorem good : w.ok := by decide +kernel

theorem support {p : Configuration 11} (hs : OnUnitSphere p) (hc : NoCollisions p)
    (he : energy p ≤ comparisonU)
    (hcap : ∀ i j : Fin 11, i ≠ j → dot (p i) (p j) ≤ 0.566898) :
    ∃ m e, Support w p m e := by
  obtain ⟨m,hm⟩ := CapChain.exists_max_dot p
  obtain ⟨i,j,hij,hd⟩ := hm.1
  refine ⟨m, support_of good hs hc hm ?_ ?_ ?_⟩
  · rw [← hd]
    simpa [w] using (dot_bounds (hs i) (hs j)).1
  · rw [← hd]
    norm_num [w]
    linarith only [hcap i j (ne_of_lt hij)]
  · exact he.trans (by norm_num [comparisonU])
end Thomson.R731.Sq
#print axioms Thomson.R731.Sq.support
